import Target
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

open scoped Matrix

namespace OuterRankThree

abbrev S₃ := Equiv.Perm (Fin 3)
abbrev x (i : Fin 3) : FreeRankThree := FreeGroup.of i

def changeZero (g : FreeRankThree) : FreeRankThree →* FreeRankThree :=
  FreeGroup.lift fun i => if i = 0 then g * x 0 * g⁻¹ else x i

@[simp] theorem changeZero_of (g : FreeRankThree) (i : Fin 3) :
    changeZero g (x i) = if i = 0 then g * x 0 * g⁻¹ else x i := by
  simp [changeZero]

theorem changeZero_inverse :
    (changeZero (x 1)⁻¹).comp (changeZero (x 1)) = MonoidHom.id _ := by
  apply FreeGroup.lift.symm.injective
  funext i
  change changeZero (x 1)⁻¹ (changeZero (x 1) (x i)) = x i
  fin_cases i <;> simp [mul_assoc]

theorem changeZero_inverse' :
    (changeZero (x 1)).comp (changeZero (x 1)⁻¹) = MonoidHom.id _ := by
  apply FreeGroup.lift.symm.injective
  funext i
  change changeZero (x 1) (changeZero (x 1)⁻¹ (x i)) = x i
  fin_cases i <;> simp [mul_assoc]

def partialConj : MulAut FreeRankThree where
  toFun := changeZero (x 1)
  invFun := changeZero (x 1)⁻¹
  left_inv z := DFunLike.congr_fun changeZero_inverse z
  right_inv z := DFunLike.congr_fun changeZero_inverse' z
  map_mul' := map_mul _

theorem commutative_image {A : Type*} [CommGroup A] (f : FreeRankThree →* A) :
    f.comp partialConj.toMonoidHom = f := by
  apply FreeGroup.lift.symm.injective
  funext i
  change f (changeZero (x 1) (x i)) = f (x i)
  fin_cases i <;> simp [mul_assoc, mul_left_comm, mul_comm]

def testMap : FreeRankThree →* S₃ :=
  FreeGroup.lift fun i => if i = 1 then Equiv.swap 0 1 else Equiv.swap 1 2

theorem testMap_splits :
    testMap (partialConj (x 0)) ≠ testMap (partialConj (x 2)) := by
  change testMap (changeZero (x 1) (x 0)) ≠ testMap (changeZero (x 1) (x 2))
  simp only [changeZero_of, ↓reduceIte, map_mul, map_inv,
    show (2 : Fin 3) ≠ 0 by decide]
  unfold testMap
  simp only [FreeGroup.lift_apply_of, show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  decide +kernel

@[simp] theorem testMap_same : testMap (x 0) = testMap (x 2) := by
  simp [testMap, show (2 : Fin 3) ≠ 1 by decide]

theorem not_inner : ¬ ∃ g : FreeRankThree, partialConj = MulAut.conj g := by
  rintro ⟨g, hg⟩
  apply testMap_splits
  simp [hg, MulAut.conj_apply, testMap_same]

def homConj : Setoid (FreeRankThree →* S₃) where
  r f h := ∃ g : S₃, ∀ a, h a = g * f a * g⁻¹
  iseqv :=
    ⟨fun f => ⟨1, fun a => by simp⟩,
      fun ⟨g, hg⟩ => ⟨g⁻¹, fun a => by simp [hg a, mul_assoc]⟩,
      fun ⟨g, hg⟩ ⟨k, hk⟩ => ⟨k * g, fun a => by simp [hg a, hk a, mul_assoc]⟩⟩

abbrev Classes := Quotient homConj

def precompose (σ : MulAut FreeRankThree) : Classes → Classes :=
  Quotient.map (fun f => f.comp σ.toMonoidHom)
    (fun _ _ ⟨g, h⟩ => ⟨g, fun a => h (σ a)⟩)

theorem precompose_mul (σ τ : MulAut FreeRankThree) (a : Classes) :
    precompose (σ * τ) a = precompose τ (precompose σ a) := by
  induction a using Quotient.inductionOn
  rfl

@[simp] theorem precompose_one (a : Classes) : precompose 1 a = a := by
  induction a using Quotient.inductionOn
  rfl

def action : MulAut FreeRankThree →* Equiv.Perm Classes where
  toFun σ :=
    ⟨precompose σ⁻¹, precompose σ,
      fun a => by rw [← precompose_mul, inv_mul_cancel, precompose_one],
      fun a => by rw [← precompose_mul, mul_inv_cancel, precompose_one]⟩
  map_one' := by ext a; exact precompose_one a
  map_mul' σ τ := by
    ext a
    change precompose (σ * τ)⁻¹ a = precompose σ⁻¹ (precompose τ⁻¹ a)
    rw [mul_inv_rev, precompose_mul]

theorem action_kills_inner (g : FreeRankThree) : action (MulAut.conj g) = 1 := by
  ext a
  induction a using Quotient.inductionOn with
  | _ f =>
    apply Quotient.sound
    refine ⟨f g, fun z => ?_⟩
    change f z = f g * f ((MulAut.conj g)⁻¹ z) * (f g)⁻¹
    rw [← (MulAut.conj).map_inv, MulAut.conj_apply]
    simp only [map_mul, map_inv, inv_inv]
    group

theorem action_detects_partialConj : action partialConj ≠ 1 := by
  intro h
  have hinv : action partialConj⁻¹ = 1 := by simp [h]
  have hclass := congrArg (fun p : Equiv.Perm Classes => p (Quotient.mk homConj testMap)) hinv
  change precompose (partialConj⁻¹)⁻¹ (Quotient.mk homConj testMap) =
    Quotient.mk homConj testMap at hclass
  rw [inv_inv] at hclass
  have hclass' : Quotient.mk homConj (testMap.comp partialConj.toMonoidHom) =
    Quotient.mk homConj testMap := hclass
  obtain ⟨g, hg⟩ := Quotient.exact hclass'.symm
  change ∀ a, testMap (partialConj a) = g * testMap a * g⁻¹ at hg
  exact testMap_splits ((hg (x 0)).trans (by rw [testMap_same, ← hg (x 2)]))

noncomputable instance : Fintype Classes := by
  letI : Finite (FreeRankThree →* S₃) :=
    Finite.of_equiv (Fin 3 → S₃) FreeGroup.lift
  exact Fintype.ofFinite Classes

noncomputable instance : DecidableEq Classes := Classical.decEq _

theorem perm_matrix_injective {V K : Type*}
    [Fintype V] [DecidableEq V] [Field K] :
    Function.Injective (Matrix.permMatrixHom (R := K) : Equiv.Perm V →* Matrix V V K) := by
  intro σ τ h
  apply inv_injective
  ext i
  have hp : (σ⁻¹).toPEquiv.toMatrix i = (τ⁻¹).toPEquiv.toMatrix i :=
    congrFun (show (σ⁻¹).permMatrix K = (τ⁻¹).permMatrix K from h) i
  rw [PEquiv.toMatrix_toPEquiv_apply, PEquiv.toMatrix_toPEquiv_apply] at hp
  have hv := congrFun hp (σ⁻¹ i)
  simpa [Pi.single_apply] using hv

noncomputable def matrix_action (K : Type*) [Field K] :
    MulAut FreeRankThree →* GL (Fin (Fintype.card Classes)) K :=
  (Units.mapEquiv (Matrix.reindexRingEquiv K
    (Fintype.equivFin Classes)).toMulEquiv).toMonoidHom.comp
    ((Matrix.permMatrixHom (R := K)).toHomUnits.comp action)

theorem matrix_action_kills_inner (K : Type*) [Field K] (g : FreeRankThree) :
    matrix_action K (MulAut.conj g) = 1 := by
  simp [matrix_action, action_kills_inner]

theorem matrix_action_detects_partialConj (K : Type*) [Field K] :
    matrix_action K partialConj ≠ 1 := by
  intro h
  apply action_detects_partialConj
  have h' := (Units.mapEquiv (Matrix.reindexRingEquiv K
    (Fintype.equivFin Classes)).toMulEquiv).injective
      (h.trans (map_one _).symm)
  have hv := congrArg (fun A : GL Classes K => A.val) h'
  apply (perm_matrix_injective (V := Classes) (K := K))
  simpa using hv

theorem partial_power_of (n : ℕ) (i : Fin 3) :
    (partialConj ^ n) (x i) =
      if i = 0 then (x 1) ^ n * x 0 * ((x 1) ^ n)⁻¹ else x i := by
  induction n with
  | zero => fin_cases i <;> simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    by_cases hi : i = 0
    · subst i
      have h0 : partialConj (x 0) = x 1 * x 0 * (x 1)⁻¹ := by
        change changeZero (x 1) (x 0) = _
        simp
      have h1 : partialConj (x 1) = x 1 := by
        change changeZero (x 1) (x 1) = _
        simp
      simp only [↓reduceIte, map_mul, map_inv, map_pow, h0, h1, pow_succ', mul_inv_rev]
      group
    · simp only [hi, ↓reduceIte]
      exact (changeZero_of _ _).trans (ite_eq_right hi)

theorem sixth_power_killed : action (partialConj ^ 6) = 1 := by
  have hexp : ∀ p : S₃, p ^ 6 = 1 := by decide +kernel
  have hpreserve (f : FreeRankThree →* S₃) :
      f.comp (partialConj ^ 6).toMonoidHom = f := by
    apply FreeGroup.lift.symm.injective
    funext i
    change f ((partialConj ^ 6) (x i)) = f (x i)
    by_cases h : i = 0
    · subst i
      simp [partial_power_of, hexp]
    · simp [partial_power_of, h]
  have hfixed : precompose (partialConj ^ 6) = id := by
    funext a
    induction a using Quotient.inductionOn with
    | _ f =>
      change Quotient.mk homConj (f.comp (partialConj ^ 6).toMonoidHom) = Quotient.mk homConj f
      rw [hpreserve]
  have hact : action (partialConj ^ 6)⁻¹ = 1 := by
    ext a
    change precompose ((partialConj ^ 6)⁻¹)⁻¹ a = a
    rw [inv_inv, hfixed]
    rfl
  simpa only [map_inv, inv_eq_one] using hact

def testMapFive : FreeRankThree →* Equiv.Perm (Fin 5) :=
  FreeGroup.lift fun i => if i = 1 then
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
    else Equiv.swap 0 1

theorem sixth_power_not_inner : ¬ ∃ g : FreeRankThree, partialConj ^ 6 = MulAut.conj g := by
  have hs : testMapFive ((partialConj ^ 6) (x 0)) ≠ testMapFive ((partialConj ^ 6) (x 2)) := by
    simp only [partial_power_of, ↓reduceIte, map_mul, map_inv, map_pow,
      show (2 : Fin 3) ≠ 0 by decide]
    unfold testMapFive
    simp only [FreeGroup.lift_apply_of, show (0 : Fin 3) ≠ 1 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    decide +kernel
  have heq : testMapFive (x 0) = testMapFive (x 2) := by
    simp [testMapFive, show (2 : Fin 3) ≠ 1 by decide]
  rintro ⟨g, hg⟩
  exact hs (by simp [hg, MulAut.conj_apply, heq])

theorem matrix_action_kills_sixth_power (K : Type*) [Field K] :
    matrix_action K (partialConj ^ 6) = 1 := by
  simp [matrix_action, sixth_power_killed]

end OuterRankThree

#print axioms OuterRankThree.commutative_image
#print axioms OuterRankThree.not_inner
#print axioms OuterRankThree.action_kills_inner
#print axioms OuterRankThree.action_detects_partialConj
#print axioms OuterRankThree.matrix_action_kills_inner
#print axioms OuterRankThree.matrix_action_detects_partialConj
#print axioms OuterRankThree.sixth_power_killed
#print axioms OuterRankThree.sixth_power_not_inner
#print axioms OuterRankThree.matrix_action_kills_sixth_power
