import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

abbrev FreeRankThree := FreeGroup (Fin 3)

def wishpool_target_prop : Prop :=
  ∃ (K : Type) (_ : Field K) (d : ℕ), 0 < d ∧
    ∃ ρ : MulAut FreeRankThree →* Matrix.GeneralLinearGroup (Fin d) K,
      ∀ σ : MulAut FreeRankThree, ρ σ = 1 ↔ ∃ g : FreeRankThree, σ = MulAut.conj g