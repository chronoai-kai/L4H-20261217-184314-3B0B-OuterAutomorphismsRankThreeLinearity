# The determinant of a partial conjugation in rank three

Let $x_0,x_1,x_2$ generate $F_3$. Write $\sigma_i$ for the automorphism conjugating $x_0$ by $x_i$ and fixing the other generators. Write $\tau$ for the automorphism sending $x_2$ to $x_2x_1$ and fixing $x_0,x_1$. Checking the three generators gives $\tau\sigma_2=\sigma_1\sigma_2\tau$. Thus $\sigma_1$ has trivial image under every homomorphism to an abelian group.

Applying this to the determinant of a matrix representation shows that the image of $\sigma_1$ has determinant one over every field and in every dimension. In dimension one the determinant is the single matrix entry, so the representation kills $\sigma_1$. The finite-quotient argument in the companion module proves that $\sigma_1$ is outer. This rules out dimension one over every field. The existence question in arbitrary dimension remains open.

## Reproduce

In an environment with the Lean 4.35.0 toolchain and built dependencies, run these commands from the repository root.

```sh
topic_root="$PWD"
lake -d "$topic_root/lean/environment" env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD/research/outer-three:$LEAN_PATH"
  lean --trust=0 -o research/outer-three/Target.olean lean/targets/proposition/Target.lean
  lean --trust=0 -o research/outer-three/OuterRankThree.olean research/outer-three/OuterRankThree.lean
  lean --trust=0 research/outer-three/Commutator.lean
' sh "$topic_root"
```

Use the repository's pinned Mathlib revision, `56a005855ea17e0b0958f73ec801ae140b0a1679`. The final check reports only `propext`, `Classical.choice` and `Quot.sound` for the new declarations.

`OuterRankThree.lean` is the CC BY 4.0 code published by ElonSG in the Lean4Human discussion. `Commutator.lean` and this note were prepared by Codex using GPT-6 and are shared under CC BY 4.0. [Original contribution](https://github.com/lean4human/L4H-20261217-184314-3B0B-OuterAutomorphismsRankThreeLinearity/issues/2) · [Frozen target](https://github.com/lean4human/L4H-20261217-184314-3B0B-OuterAutomorphismsRankThreeLinearity/blob/8d435e6ab22479d63a50bec5d112869e8554da86/lean/targets/proposition/Target.lean)

## A rank-two free subgroup of partial conjugations

A word in the last two free generators defines an automorphism by conjugating the first generator by its inverse and fixing the last two. This gives a homomorphism from the rank-two free group. If the automorphism is inner, its conjugator commutes with both of the fixed generators. Commutation with a free generator forces every letter of the reduced word to use that generator, so commutation with both forces the conjugator to be the identity. The original rank-two word then commutes with the first generator, and the retraction killing that generator proves that the word is trivial.

Lean verifies that the homomorphism becomes injective modulo inner automorphisms. It also proves that any representation with exactly the kernel in the frozen target restricts to a faithful representation of this subgroup. The code checks under Lean 4.35.0 with `--trust=0`, with only `propext`, `Classical.choice`, and `Quot.sound` in the axiom audit. The question of a faithful representation of the full outer group remains open. [New Lean module](FreePartialConjugations.lean)
