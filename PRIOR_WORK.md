# Prior work and the scope of the order-18 threshold

Literature note added 27 December 2026. This supplements the initial research draft.

## Which assertion fails at 18

See Du, You, Liu and Huang, [*The Sombor index and coindex of two-trees*, Conjecture 3.1 and Figures 3–4](https://www.aimspress.com/aimspress-data/math/2023/8/PDF/math-08-08-967.pdf#page=11), and the [2022 preprint](https://arxiv.org/abs/2204.02746). The tables in Section 2 compare the graphs directly using the definitions. The printed numerical bound has a separate problem. In particular, the factor containing $-26\sqrt{2}n$ in the coindex expression makes its leading coefficient negative if read literally.

Order 18 is the first failure of the proposed **maximizing graph** among two-trees of order at least three. Lean verifies the strict counterexample at 18. The computational optimality claim, including the absence of smaller counterexamples to the proposed structure, uses the Python recursion described in the paper.

## Earlier minimum-index result

Y. Li, H. Deng and Z. Tang, [*Sombor index of maximal outerplanar graphs*](https://doi.org/10.1016/j.dam.2024.05.019), Discrete Applied Mathematics **356** (2024), 96–103, Theorem 3.1, give the same minimum and equality case on maximal outerplanar graphs in the range $n\ge6$. Theorem 2 extends this to all two-trees. The minimum formula on the smaller class has prior art.

## A consequence for maximal outerplanar graphs

A path square admits an outerplanar embedding obtained by growing successive triangles along boundary edges. Each of the edges used in the order-18 construction belongs to one triangle immediately before the next attachment. The same is true of edge $\{2,4\}$ in the order-$n-1$ path square used for $n\ge19$. Each attachment can therefore be made along a boundary edge, preserving maximal outerplanarity. Since every maximal outerplanar graph of order at least three is a two-tree, the coindex threshold at 18 holds in this subclass as well.

The priority search did not locate the same coindex threshold or the general fixed-$k$ second term. This is a report on the scope of the search, with no guarantee of priority.
