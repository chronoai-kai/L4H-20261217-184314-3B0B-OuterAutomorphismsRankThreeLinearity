import Mathlib

namespace OuterRankThree

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Compare the three ranks by injecting the fixed space of the product
into the intersection of the two images. -/
theorem rank_sum_of_product {X Y : V →ₗ[K] V}
    (span : (X - LinearMap.id).range ⊔ (Y - LinearMap.id).range = ⊤)
    (fixed : Disjoint (X - LinearMap.id).ker (Y - LinearMap.id).ker) :
    2 * Module.finrank K V ≤
      Module.finrank K (X - LinearMap.id).range +
      Module.finrank K (Y - LinearMap.id).range +
      Module.finrank K (X.comp Y - LinearMap.id).range := by
  let dX : V →ₗ[K] V := X - LinearMap.id
  let dY : V →ₗ[K] V := Y - LinearMap.id
  let dXY : V →ₗ[K] V := X.comp Y - LinearMap.id
  let A := dX.range
  let B := dY.range
  let P := dXY.ker
  have fixedProduct (v : P) : X (Y v.val) = v.val := by
    have hz : dXY v.val = 0 := LinearMap.mem_ker.mp v.property
    exact sub_eq_zero.mp (by simpa only [dXY, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply] using hz)
  have memBoth (v : P) : dY v.val ∈ A ⊓ B := by
    constructor
    · refine ⟨-Y v.val, ?_⟩
      simp only [dX, dY, LinearMap.sub_apply, LinearMap.id_apply, map_neg, fixedProduct v]
      abel
    · exact ⟨v.val, rfl⟩
  let f : P →ₗ[K] (A ⊓ B : Submodule K V) :=
    (dY.comp P.subtype).codRestrict (A ⊓ B) memBoth
  have fi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro v hv
    have hY : dY v.val = 0 := by
      have h : f v = 0 := LinearMap.mem_ker.mp hv
      exact congrArg Subtype.val h
    have eqY : Y v.val = v.val := by
      exact sub_eq_zero.mp (by simpa only [dY, LinearMap.sub_apply, LinearMap.id_apply] using hY)
    have hX : dX v.val = 0 := by
      have hx := fixedProduct v
      rw [eqY] at hx
      simpa only [dX, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] using hx
    have bot : v.val ∈ (⊥ : Submodule K V) :=
      (disjoint_iff_inf_le).mp fixed ⟨LinearMap.mem_ker.mpr hX, LinearMap.mem_ker.mpr hY⟩
    have zero : v.val = 0 := by simpa using bot
    have vZero : v = 0 := Subtype.ext zero
    exact vZero ▸ zero_mem _
  have injectiveBound : Module.finrank K P ≤ Module.finrank K (A ⊓ B : Submodule K V) :=
    LinearMap.finrank_le_finrank_of_injective fi
  have images := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [show A ⊔ B = ⊤ from span, finrank_top] at images
  have product := LinearMap.finrank_range_add_finrank_ker dXY
  change Module.finrank K (X.comp Y - LinearMap.id).range + Module.finrank K P =
    Module.finrank K V at product
  change _ ≤ Module.finrank K A + Module.finrank K B + _
  omega

theorem equal_rank_of_product {X Y : V →ₗ[K] V}
    (span : (X - LinearMap.id).range ⊔ (Y - LinearMap.id).range = ⊤)
    (fixed : Disjoint (X - LinearMap.id).ker (Y - LinearMap.id).ker)
    (sameY : Module.finrank K (Y - LinearMap.id).range = Module.finrank K (X - LinearMap.id).range)
    (sameProduct : Module.finrank K (X.comp Y - LinearMap.id).range = Module.finrank K (X - LinearMap.id).range) :
    2 * Module.finrank K V ≤ 3 * Module.finrank K (X - LinearMap.id).range := by
  have ranks := rank_sum_of_product span fixed
  rw [sameY, sameProduct] at ranks
  omega

end OuterRankThree

#print axioms OuterRankThree.equal_rank_of_product
