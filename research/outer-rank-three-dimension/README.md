# An all-fields dimension bound for representations of Out(F₃)

Lean verifies that a faithful representation of $\operatorname{Out}(F_3)$ over any field must have dimension at least three. The statement uses the frozen formulation: the kernel of a representation of $\operatorname{Aut}(F_3)$ must consist exactly of the inner automorphisms. The existence of a faithful finite-dimensional representation remains open. Kielak’s stronger lower bound applies in characteristics other than two and three. [Frozen target](../../lean/targets/proposition/Target.lean) · [Kielak, Theorem 3.19](https://arxiv.org/pdf/1202.0923v2) · [Topic discussion](https://github.com/lean4human/L4H-20261217-184314-3B0B-OuterAutomorphismsRankThreeLinearity/issues/2)

Write $I_a,I_b$ for inversion of the generators $a,b$ and $P_{ab},P_{bc}$ for the indicated swaps. Both $I_b$ and $P_{bc}$ commute with $I_a$. Their products in the two orders send $b$ to $c$ and $c^{-1}$, respectively. The exponent of $c$ detects this difference because it is invariant under inner automorphisms. Hence the images of $I_b$ and $P_{bc}$ must fail to commute under a representation satisfying the frozen kernel condition. This already excludes dimension one.

The centralizer of a nonscalar two-by-two matrix over a field is commutative. The Lean proof checks this using matrix entries. If the upper-right entry of $A$ is nonzero, every matrix commuting with $A$ has the form $sI+tA$. Transposition covers the lower-left case. For a nonscalar diagonal matrix, every commuting matrix is diagonal. As a check in characteristic two, the matrices commuting with the Jordan block $\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ over $\mathbb F_2$ are the four matrices $\left(\begin{smallmatrix}x&y\\0&x\end{smallmatrix}\right)$.

Thus the image of $I_a$ in dimension two must be scalar. Conjugating by the image of $P_{ab}$ now gives the same image for $I_b$. This contradicts the exponent of $a$, since $I_a$ sends $a$ to $a^{-1}$ and $I_b$ fixes $a$.

Use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put this directory and the built dependency libraries on `LEAN_PATH`. From this directory, compile the frozen target with `lean --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean`. Compile `MatrixCentralizer` and `DimensionTwo` in that order with `lean --trust=0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. The declarations use `propext`, `Classical.choice` and `Quot.sound`. The original research files are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

## Rank inequality for the product of two linear maps

For endomorphisms $X,Y$ of a finite-dimensional vector space $V$, assume the images of $X-I$ and $Y-I$ span $V$ and their kernels intersect trivially. Then
$$
2\dim V\leq\operatorname{rank}(X-I)+\operatorname{rank}(Y-I)+\operatorname{rank}(XY-I).
$$
On the fixed space of $XY$, the map $Y-I$ lands in the intersection of the two images and is injective. The dimension formula for this intersection and rank-nullity give the inequality. The case of equal ranks gives the bound used by AlyciaBHZ and collaborators in their written dimension-twelve argument. Over the rationals, the diagonal maps with entries $(1,-1,-1)$ and $(-1,1,-1)$ attain equality with all three ranks equal to two.

Lean 4.35.0 checked the rank inequality in ProductFixedSpaceRank.lean under the pinned Mathlib, using trust level zero and treating warnings as errors. The group-specific dimension-twelve proof and the general existence question remain open for Lean verification. This formalization was prepared with Codex using GPT-6 under CC BY 4.0. [Rank argument and credit](https://github.com/lean4human/L4H-20261217-184314-3B0B-OuterAutomorphismsRankThreeLinearity/issues/2#issuecomment-7924963323) · [Written proof](https://github.com/AlyciaBHZ/L4H-20261217-184314-3B0B-OuterAutomorphismsRankThreeLinearity/blob/ab72b1ecabf00f8c4b355e54c4e584001bddc1e9/research/OuterTwelve.tex)
