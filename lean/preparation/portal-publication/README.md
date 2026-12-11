# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Real negative roots of Ehrhart numerators for generalized snake order polytopes

## Original statement

    Let $w=\varepsilon a_1\cdots a_n$ be a generalized snake word with $n\ge 1$ and $a_j\in\{L,R\}$, and let $P(w)$ be its generalized snake poset. For each $t\in\mathbb Z_{\ge 0}$, let $L(w;t)$ count the integer points in $t\mathcal O(P(w))$.
    
    Define the Ehrhart numerator $h^*(w;z)$ by the identity of formal power series
    $$\sum_{t\ge 0}L(w;t)z^t=\frac{h^*(w;z)}{(1-z)^{2n+5}}.$$
    For every such word $w$, is every complex root of $h^*(w;z)$ a strictly negative real number?

## Source or original work

    Eon Lee, Andrés R. Vindas-Meléndez, and Zhi Wang. Generalized Snake Posets, Order Polytopes, and Lattice-Point Enumeration. arXiv preprint, version two, February twenty-seven, twenty twenty-six. Section Five, Conjecture Five dot One, part one, page twenty-eight.

## Definitions and assumptions

    Construct $P(w)$ on $\{0,\ldots,2n+3\}$. Begin with the covers $1\prec 0$, $2\prec 0$, $3\prec 1$, and $3\prec 2$. At step $j$ for $1\le j\le n$, add elements $2j+2$ and $2j+3$ and the covers $2j+3\prec 2j+1$, $2j+3\prec 2j+2$, and $2j+2\prec u_j$. Set $u_j=2j-1$ if $j=1$ and $a_1=L$, or if $j\ge 2$ and $a_{j-1}\ne a_j$. Set $u_j=2j$ in all other cases. The order polytope $\mathcal O(P(w))$ consists of the points in $[0,1]^{2n+4}$ satisfying $x_a\le x_b$ whenever $a\prec b$ is a cover.
