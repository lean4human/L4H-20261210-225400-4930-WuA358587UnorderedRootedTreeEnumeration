# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wu’s generating function and recurrence for unordered rooted trees

## Original statement

    Let $a(n)$ count isomorphism classes of unordered rooted trees on $n$ vertices for which the height equals the number of internal vertices. The height is the number of vertices on a longest path from the root to a leaf. An internal vertex has at least one child.
    
    Prove that the ordinary generating function is
    
    $$
    \sum_{n=0}^{\infty} a(n)x^n
    = \frac{x^5(x^2-x+1)}{(x-1)^2(x+1)(2x-1)^2}.
    $$
    
    The initial values are $(a(1),\ldots,a(7))=(0,0,0,0,1,4,14)$. Prove that for every integer $n>7$ the counts satisfy
    
    $$
    a(n)=5a(n-1)-7a(n-2)-a(n-3)+8a(n-4)-4a(n-5).
    $$

## Source or original work

    Chai Wah Wu, OEIS A358587, revision 14, both conjectural formulas dated 15 April 2024. Gus Wiseman created the sequence entry on 23 November 2022.

## Definitions and assumptions

    Tree isomorphisms preserve the root, and the children have no prescribed order. There is no rooted tree on zero vertices, so $a(0)=0$. Interpret the generating function in $\mathbb{Z}[[x]]$ and the signed recurrence over $\mathbb{Z}$.
