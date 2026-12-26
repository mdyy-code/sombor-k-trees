# The Sombor coindex of k-trees

[Prior work and scope of the claims](PRIOR_WORK.md) · Literature update, 27 December 2026

[Paper (PDF)](Sombor.pdf) · [LaTeX source](Sombor.tex) · [Lean proof](Kernel.lean) · [Finite optimization](threshold.py)

Research draft for independent review, 27 December 2026.

[Du, You, Liu and Huang, Conjecture 3.1](https://doi.org/10.3934/math.2023967) proposes the square of a path for two extremal problems on two-trees. The coindex sums $\sqrt{d_u^2+d_v^2}$ over unordered **nonedges** using degrees in the original graph. The index uses edges.

## First failure at 18 vertices

The squared path uniquely maximizes the coindex up to order 17. It fails for every order from 18 onwards. A maximizing graph at 18 has four vertices of degree 2, two of degree 3, eight of degree 4 and four of degree 5. All maximizers at this order have this degree multiset. Uniqueness up to isomorphism at 18 is not claimed.

Here is the entire construction at order 18. Start from the square of the path on vertices 1 through 9. Attach each new vertex to the ends of the indicated existing edge.

| Vertex | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| First endpoint | 7 | 9 | 10 | 11 | 8 | 8 | 14 | 14 | 15 |
| Second endpoint | 9 | 10 | 11 | 12 | 9 | 14 | 15 | 16 | 16 |

The improvement over the squared path exceeds 0.246. For $n\ge19$ a simpler counterexample attaches vertex $n$ to edge $\{2,4\}$ in the square of the path on $1,\ldots,n-1$.

## Further results

- The squared path uniquely minimizes the index for $n\ge6$. The paper gives a corrected numerical formula.
- For every fixed positive integer $k$, the maximum coindex is $(1+1/\sqrt2)kn^2-2^{3/4}(kn)^{3/2}+O_k(n)$. The paper gives matching constructions and degree stability.
- For norms of order $2\le p<\infty$, the second coefficient is characterized by an optimization over probability measures. The single-scale optimum changes at a critical exponent between 4.704 and 4.705. Section 7 bounds the number of support points required as $p$ grows.

## Reproduce

Use Git, elan, Python 3.10 or later and the pinned Lean 4.36.0 toolchain. Run the following in the repository root.

```sh
python verify.py --fetch
```

For a checkout with Mathlib already available use `python verify.py`. The verifier runs Lake, checks the axiom reports for seven Lean declarations, and runs both Python programs with assertions enabled. The Python code requires only the standard library.

| Component | Scope |
| --- | --- |
| [Kernel.lean](Kernel.lean) | `Sombor.counterexample18` proves the existence of a legal two-tree with coindex greater than that of the 18-vertex squared path by more than 0.246. It checks the actual graph and nonedge sums. Other declarations verify two parametric inequalities and the sharp finite inequality of Lemma 3. |
| [threshold.py](threshold.py) | Exact finite optimization at orders 6 through 18 by degree lists and recursion on a rooted edge. Integer enclosures and exact radical coefficients protect comparisons. Orders 3 through 5 are handled in the paper. |
| [check.py](check.py) | Independent attachment-history enumeration through order 9, checks of examples from both infinite families and rational bounds for the critical exponent. See [check.txt](check.txt). |

The proof of finite optimality uses Python and the justification in Section 2. Lean independently proves the order-18 strict counterexample. The graph reductions for the infinite families, minimum index, asymptotic and analytic results are written arguments.

OpenAI ChatGPT/Codex assisted with the research, code and writing. This draft has not been peer reviewed. Priority has not been established.
