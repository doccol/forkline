use forkline_base::{FileId, Span};

use crate::kind::SyntaxKind;
use crate::lexer::Token;

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct NodeId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct TokenId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum SyntaxElement {
    Node(NodeId),
    Token(TokenId),
}

#[derive(Clone, Debug)]
pub struct SyntaxNode {
    pub kind: SyntaxKind,
    pub parent: Option<NodeId>,
    pub span: Span,
    pub children: Vec<SyntaxElement>,
}

/// Lossless Concrete Syntax Tree (CST) covering 100% of source bytes.
#[derive(Clone, Debug)]
pub struct SyntaxTree {
    pub file: FileId,
    pub tokens: Vec<Token>,
    pub nodes: Vec<SyntaxNode>,
    pub root: NodeId,
}

impl SyntaxTree {
    pub fn node(&self, id: NodeId) -> &SyntaxNode {
        &self.nodes[id.0 as usize]
    }

    pub fn token(&self, id: TokenId) -> Token {
        self.tokens[id.0 as usize]
    }

    pub fn token_text<'a>(&self, id: TokenId, src: &'a str) -> &'a str {
        let span = self.tokens[id.0 as usize].span;
        &src[span.start as usize..span.end as usize]
    }

    pub fn node_text<'a>(&self, id: NodeId, src: &'a str) -> &'a str {
        let span = self.nodes[id.0 as usize].span;
        &src[span.start as usize..span.end as usize]
    }

    /// Reconstruct exact original text by walking all leaf tokens in tree order.
    pub fn reconstruct_text(&self, src: &str) -> String {
        let mut out = String::with_capacity(src.len());
        let mut stack = vec![SyntaxElement::Node(self.root)];
        while let Some(elem) = stack.pop() {
            match elem {
                SyntaxElement::Token(tid) => out.push_str(self.token_text(tid, src)),
                SyntaxElement::Node(nid) => {
                    for &child in self.node(nid).children.iter().rev() {
                        stack.push(child);
                    }
                }
            }
        }
        out
    }

    pub fn child_nodes(&self, id: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        self.node(id).children.iter().filter_map(|e| match *e {
            SyntaxElement::Node(n) => Some(n),
            SyntaxElement::Token(_) => None,
        })
    }

    pub fn sig_tokens(&self, id: NodeId) -> impl Iterator<Item = TokenId> + '_ {
        self.node(id).children.iter().filter_map(|e| match *e {
            SyntaxElement::Token(t) if !self.tokens[t.0 as usize].kind.is_trivia() => Some(t),
            _ => None,
        })
    }

    pub fn psl_comments(&self) -> impl Iterator<Item = TokenId> + '_ {
        self.tokens
            .iter()
            .enumerate()
            .filter_map(|(i, t)| (t.kind == SyntaxKind::PslComment).then_some(TokenId(i as u32)))
    }
}

/// Checkpoint for retroactive node wrapping (e.g., Pratt expressions and labeled statements).
#[derive(Copy, Clone, Debug)]
pub struct Checkpoint {
    parent: NodeId,
    child_index: usize,
}

pub struct TreeBuilder {
    file: FileId,
    tokens: Vec<Token>,
    nodes: Vec<SyntaxNode>,
    stack: Vec<NodeId>,
}

impl TreeBuilder {
    pub fn new(file: FileId, tokens: Vec<Token>) -> Self {
        let root = NodeId(0);
        let root_node = SyntaxNode {
            kind: SyntaxKind::Root,
            parent: None,
            span: Span::new(file, 0, 0),
            children: Vec::new(),
        };
        Self {
            file,
            tokens,
            nodes: vec![root_node],
            stack: vec![root],
        }
    }

    pub fn checkpoint(&self) -> Checkpoint {
        let parent = *self.stack.last().expect("root always on stack");
        Checkpoint {
            parent,
            child_index: self.nodes[parent.0 as usize].children.len(),
        }
    }

    pub fn start_node(&mut self, kind: SyntaxKind) -> NodeId {
        let parent = *self.stack.last().expect("root always on stack");
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(SyntaxNode {
            kind,
            parent: Some(parent),
            span: Span::new(self.file, 0, 0),
            children: Vec::new(),
        });
        self.nodes[parent.0 as usize]
            .children
            .push(SyntaxElement::Node(id));
        self.stack.push(id);
        id
    }

    pub fn start_node_at(&mut self, cp: Checkpoint, kind: SyntaxKind) -> NodeId {
        debug_assert_eq!(
            Some(cp.parent),
            self.stack.last().copied(),
            "start_node_at called at wrong nesting depth"
        );
        let id = NodeId(self.nodes.len() as u32);
        let drained: Vec<SyntaxElement> = self.nodes[cp.parent.0 as usize]
            .children
            .drain(cp.child_index..)
            .collect();
        for &elem in &drained {
            if let SyntaxElement::Node(child_id) = elem {
                self.nodes[child_id.0 as usize].parent = Some(id);
            }
        }
        self.nodes.push(SyntaxNode {
            kind,
            parent: Some(cp.parent),
            span: Span::new(self.file, 0, 0),
            children: drained,
        });
        self.nodes[cp.parent.0 as usize]
            .children
            .push(SyntaxElement::Node(id));
        self.stack.push(id);
        id
    }

    pub fn token(&mut self, tid: TokenId) {
        let parent = *self.stack.last().expect("root always on stack");
        self.nodes[parent.0 as usize]
            .children
            .push(SyntaxElement::Token(tid));
    }

    pub fn finish_node(&mut self) {
        if self.stack.len() > 1 {
            let id = self.stack.pop().unwrap();
            self.compute_span(id);
        }
    }

    pub fn finish(mut self) -> SyntaxTree {
        while self.stack.len() > 1 {
            let id = self.stack.pop().unwrap();
            self.compute_span(id);
        }
        self.compute_span(NodeId(0));
        SyntaxTree {
            file: self.file,
            tokens: self.tokens,
            nodes: self.nodes,
            root: NodeId(0),
        }
    }

    fn compute_span(&mut self, id: NodeId) {
        let mut first: Option<u32> = None;
        let mut last: Option<u32> = None;
        for &elem in &self.nodes[id.0 as usize].children {
            let sp = match elem {
                SyntaxElement::Token(tid) => self.tokens[tid.0 as usize].span,
                SyntaxElement::Node(nid) => self.nodes[nid.0 as usize].span,
            };
            if sp.start == 0 && sp.end == 0 && matches!(elem, SyntaxElement::Node(_)) {
                continue;
            }
            first = Some(first.map_or(sp.start, |f| f.min(sp.start)));
            last = Some(last.map_or(sp.end, |l| l.max(sp.end)));
        }
        if let (Some(s), Some(e)) = (first, last) {
            self.nodes[id.0 as usize].span = Span::new(self.file, s, e);
        }
    }
}
