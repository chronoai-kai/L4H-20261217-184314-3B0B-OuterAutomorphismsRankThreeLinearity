import OuterRankThree
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace OuterRankThree

open FreeGroup

private theorem letter_eq_of_commutes {α : Type*} [DecidableEq α]
    {g : FreeGroup α} {a : α} (commutes : of a * g = g * of a)
    {b : α × Bool} (mem : b ∈ g.toWord) : b.1 = a := by
  by_contra different
  have indices := congrArg (fun w : FreeGroup α => w.toWord.idxOf b) commutes
  rw [idxOf_toWord_of_mul_eq g different, idxOf_toWord_mul_of_eq g different mem] at indices
  split at indices
  · rename_i head
    cases reduced : g.toWord with
    | nil => simp [reduced] at mem
    | cons first rest =>
      have firstEq : first = (a, false) := by simpa [reduced] using head
      have ne : first ≠ b := by
        intro eq
        exact different (congrArg Prod.fst (eq.symm.trans firstEq))
      rw [reduced, List.idxOf_cons_ne _ ne] at indices
      omega
  · omega

private theorem eq_one_of_commutes_two {α : Type*} [DecidableEq α]
    {g : FreeGroup α} {a b : α} (different : a ≠ b)
    (ha : of a * g = g * of a) (hb : of b * g = g * of b) : g = 1 := by
  apply toWord_eq_nil_iff.mp
  cases reduced : g.toWord with
  | nil => rfl
  | cons letter rest =>
    have mem : letter ∈ g.toWord := by simp [reduced]
    exact False.elim (different ((letter_eq_of_commutes ha mem).symm.trans
      (letter_eq_of_commutes hb mem)))

abbrev Two := FreeGroup (Fin 2)

def includeLastTwo : Two →* FreeRankThree := FreeGroup.map Fin.succ

private def killZero : FreeRankThree →* FreeRankThree :=
  FreeGroup.lift fun i => if i = 0 then 1 else x i

private theorem killZero_preserves (g : Two) :
    killZero (includeLastTwo g) = includeLastTwo g := by
  have equal : killZero.comp includeLastTwo = includeLastTwo := by
    apply FreeGroup.ext_hom
    intro i
    change killZero (x i.succ) = x i.succ
    simp [killZero]
  exact DFunLike.congr_fun equal g

private theorem killZero_of_commutes {w : FreeRankThree} (commutes : x 0 * w = w * x 0) :
    killZero w = 1 := by
  rw [← FreeGroup.mk_toWord (x := w)]
  change FreeGroup.lift (fun i => if i = 0 then 1 else x i) (FreeGroup.mk w.toWord) = 1
  rw [FreeGroup.lift_mk]
  have each : ∀ b ∈ w.toWord, (if b.1 = 0 then (1 : FreeRankThree) else x b.1) = 1 := by
    intro b hb
    simp [letter_eq_of_commutes commutes hb]
  have mapOne : w.toWord.map
      (fun b => cond b.2 (if b.1 = 0 then (1 : FreeRankThree) else x b.1)
        (if b.1 = 0 then 1 else x b.1)⁻¹) = w.toWord.map (fun _ => 1) := by
    apply List.map_congr_left
    intro b hb
    simp [each b hb]
  rw [mapOne]
  simp

private theorem changeZero_fixes_inclusion (z : FreeRankThree) (g : Two) :
    changeZero z (includeLastTwo g) = includeLastTwo g := by
  have equal : (changeZero z).comp includeLastTwo = includeLastTwo := by
    apply FreeGroup.ext_hom
    intro i
    change changeZero z (x i.succ) = x i.succ
    simp
  exact DFunLike.congr_fun equal g

private theorem changeZero_one : changeZero 1 = MonoidHom.id FreeRankThree := by
  apply FreeGroup.ext_hom
  intro i
  by_cases eq : i = 0
  · simp [eq]
  · simp [eq]

private theorem changeZero_comp (g h : Two) :
    (changeZero (includeLastTwo g)).comp (changeZero (includeLastTwo h)) =
      changeZero (includeLastTwo (h * g)) := by
  apply FreeGroup.ext_hom
  intro i
  change changeZero (includeLastTwo g) (changeZero (includeLastTwo h) (x i)) =
    changeZero (includeLastTwo (h * g)) (x i)
  by_cases eq : i = 0
  · subst i
    simp [mul_assoc, changeZero_fixes_inclusion]
  · simp [eq]

private def conjugateFirst (g : Two) : MulAut FreeRankThree where
  toFun := changeZero (includeLastTwo g⁻¹)
  invFun := changeZero (includeLastTwo g)
  left_inv w := by
    have equal : (changeZero (includeLastTwo g)).comp (changeZero (includeLastTwo g⁻¹)) =
        MonoidHom.id FreeRankThree := by
      rw [changeZero_comp, inv_mul_cancel, _root_.map_one includeLastTwo, changeZero_one]
    exact DFunLike.congr_fun equal w
  right_inv w := by
    have equal : (changeZero (includeLastTwo g⁻¹)).comp (changeZero (includeLastTwo g)) =
        MonoidHom.id FreeRankThree := by
      rw [changeZero_comp, mul_inv_cancel, _root_.map_one includeLastTwo, changeZero_one]
    exact DFunLike.congr_fun equal w
  map_mul' := map_mul _

def conjugateFirstHom : Two →* MulAut FreeRankThree where
  toFun := conjugateFirst
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    change changeZero (includeLastTwo (1 : Two)⁻¹) = MonoidHom.id FreeRankThree
    rw [inv_one, _root_.map_one includeLastTwo, changeZero_one]
  map_mul' g h := by
    apply MulEquiv.toMonoidHom_injective
    change changeZero (includeLastTwo (g * h)⁻¹) =
      (changeZero (includeLastTwo g⁻¹)).comp (changeZero (includeLastTwo h⁻¹))
    rw [changeZero_comp, mul_inv_rev]

/-- The partial conjugations of the first generator by words in the other
two generators give a free subgroup of rank two in the outer quotient. -/
theorem conjugateFirst_inner_iff (g : Two) :
    (∃ w : FreeRankThree, conjugateFirstHom g = MulAut.conj w) ↔ g = 1 := by
  constructor
  · rintro ⟨w, equal⟩
    have fixes (i : Fin 3) (nonzero : i ≠ 0) : x i * w = w * x i := by
      have h := DFunLike.congr_fun equal (x i)
      change changeZero (includeLastTwo g⁻¹) (x i) = w * x i * w⁻¹ at h
      rw [changeZero_of, ite_eq_right nonzero] at h
      exact (eq_mul_inv_iff_mul_eq.mp h)
    have wOne : w = 1 := eq_one_of_commutes_two (show (1 : Fin 3) ≠ 2 by decide)
      (fixes 1 (by decide)) (fixes 2 (by decide))
    have h := DFunLike.congr_fun equal (x 0)
    rw [wOne] at h
    change changeZero (includeLastTwo g⁻¹) (x 0) = 1 * x 0 * (1 : FreeRankThree)⁻¹ at h
    simp only [changeZero_of, ite_true, inv_one, mul_one, one_mul] at h
    have commutes : x 0 * includeLastTwo g⁻¹ = includeLastTwo g⁻¹ * x 0 :=
      (mul_inv_eq_iff_eq_mul.mp h).symm
    have image : includeLastTwo g⁻¹ = 1 :=
      (killZero_preserves g⁻¹).symm.trans (killZero_of_commutes commutes)
    have gInv : g⁻¹ = 1 := by
      apply FreeGroup.map_injective (Fin.succ_injective 2)
      change includeLastTwo g⁻¹ = includeLastTwo 1
      simpa only [_root_.map_one] using image
    simpa using gInv
  · rintro rfl
    exact ⟨1, by simp⟩

theorem injective_on_free_partial_conjugations {G : Type*} [Group G]
    (ρ : MulAut FreeRankThree →* G)
    (innerKernel : ∀ σ, ρ σ = 1 ↔ ∃ w : FreeRankThree, σ = MulAut.conj w) :
    Function.Injective (ρ.comp conjugateFirstHom) := by
  intro a b same
  change ρ (conjugateFirstHom a) = ρ (conjugateFirstHom b) at same
  have trivial : ρ (conjugateFirstHom (a * b⁻¹)) = 1 := by simp [same]
  have quotientOne := (conjugateFirst_inner_iff (a * b⁻¹)).mp ((innerKernel _).mp trivial)
  calc
    a = (a * b⁻¹) * b := by simp
    _ = b := by rw [quotientOne, one_mul]

end OuterRankThree

#print axioms OuterRankThree.conjugateFirst_inner_iff
#print axioms OuterRankThree.injective_on_free_partial_conjugations
