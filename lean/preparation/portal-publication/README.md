# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are the construction conditions for generalized action graphs necessary?

## Original statement

    Must every sequence $(s_n)_{n\ge 0}$ that admits a sequence of generalized action graphs satisfy the following conditions? The initial term is $s_0=1$, and there is a sequence $(z_i)_{i\ge 1}$ of strictly positive integers such that $z_1=s_1$ and, for every integer $n\ge 2$,
    $$
    s_n=z_n+\sum_{i=1}^{n-1}z_i s_{n-i}.
    $$

## Source or original work

    Sarah Klanderman, Katy McDicken, and Amelia Tebbe, Conditions for building generalized action graphs from sequences, first arXiv version. The question is in the final paragraph of Section Six on page fifteen. The conditions are in Theorem Two dot One and the graph axioms are in Definition Four dot One.

## Definitions and assumptions

    Let $(s_n)_{n\ge 0}$ be a sequence of positive integers. In a sequence $(G_n)_{n\ge 0}$ of generalized action graphs, vertices are labeled by the stage at which they are introduced. Each new vertex after stage zero is attached as a child of a vertex in the previous graph, with an edge pointing toward the child. The sequence realizes $(s_n)_{n\ge 0}$ if it satisfies the following axioms.
    
    1. The graph $G_0$ consists of $s_0$ vertices labeled zero with no edges. At each stage $n\ge 1$, retain the previous graph and attach exactly $s_n$ new vertices with label $n$.
    2. For every $n\ge 0$ and every vertex of $G_n$, the subtree induced by that vertex and its directed descendants is isomorphic as a rooted directed tree to some $G_k$ with $0\le k\le n$. The labels in the copy may be shifted by a common additive offset.
    3. Every leaf of $G_n$ has label $n$.
