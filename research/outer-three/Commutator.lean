import OuterRankThree

open scoped Matrix

namespace OuterRankThree

private def changeTwo (g : FreeRankThree) : FreeRankThree →* FreeRankThree :=
  FreeGroup.lift fun i => if i = 2 then x 2 * g else x i

@[simp] private theorem changeTwo_of (g : FreeRankThree) (i : Fin 3) :
    changeTwo g (x i) = if i = 2 then x 2 * g else x i := by
  simp [changeTwo]

private def rightNielsen : MulAut FreeRankThree where
  toFun := changeTwo (x 1)
  invFun := changeTwo (x 1)⁻¹
  left_inv := by
    have inverse : (changeTwo (x 1)⁻¹).comp (changeTwo (x 1)) = MonoidHom.id _ := by
      apply FreeGroup.lift.symm.injective
      funext i
      change changeTwo (x 1)⁻¹ (changeTwo (x 1) (x i)) = x i
      fin_cases i <;> simp [mul_assoc]
    exact DFunLike.congr_fun inverse
  right_inv := by
    have inverse : (changeTwo (x 1)).comp (changeTwo (x 1)⁻¹) = MonoidHom.id _ := by
      apply FreeGroup.lift.symm.injective
      funext i
      change changeTwo (x 1) (changeTwo (x 1)⁻¹ (x i)) = x i
      fin_cases i <;> simp [mul_assoc]
    exact DFunLike.congr_fun inverse
  map_mul' := map_mul _

private def partialConjTwo : MulAut FreeRankThree where
  toFun := changeZero (x 2)
  invFun := changeZero (x 2)⁻¹
  left_inv := by
    have inverse : (changeZero (x 2)⁻¹).comp (changeZero (x 2)) = MonoidHom.id _ := by
      apply FreeGroup.lift.symm.injective
      funext i
      change changeZero (x 2)⁻¹ (changeZero (x 2) (x i)) = x i
      fin_cases i <;> simp [mul_assoc]
    exact DFunLike.congr_fun inverse
  right_inv := by
    have inverse : (changeZero (x 2)).comp (changeZero (x 2)⁻¹) = MonoidHom.id _ := by
      apply FreeGroup.lift.symm.injective
      funext i
      change changeZero (x 2) (changeZero (x 2)⁻¹ (x i)) = x i
      fin_cases i <;> simp [mul_assoc]
    exact DFunLike.congr_fun inverse
  map_mul' := map_mul _

private theorem nielsen_commutation :
    rightNielsen * partialConjTwo = partialConj * (partialConjTwo * rightNielsen) := by
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.lift.symm.injective
  funext i
  change changeTwo (x 1) (changeZero (x 2) (x i)) =
    changeZero (x 1) (changeZero (x 2) (changeTwo (x 1) (x i)))
  fin_cases i <;> simp [mul_assoc]

theorem partialConj_killed_by_commutative_image {A : Type*} [CommGroup A]
    (ρ : MulAut FreeRankThree →* A) : ρ partialConj = 1 := by
  have equal := congrArg ρ nielsen_commutation
  simp only [map_mul] at equal
  rw [mul_comm (ρ rightNielsen)] at equal
  exact mul_right_cancel (by simpa using equal.symm :
    ρ partialConj * (ρ partialConjTwo * ρ rightNielsen) =
      1 * (ρ partialConjTwo * ρ rightNielsen))

theorem partialConj_image_det_one (K : Type*) [Field K] (d : ℕ)
    (ρ : MulAut FreeRankThree →* GL (Fin d) K) :
    Matrix.GeneralLinearGroup.det (ρ partialConj) = 1 :=
  partialConj_killed_by_commutative_image (Matrix.GeneralLinearGroup.det.comp ρ)

theorem one_dimensional_representation_has_outer_kernel_element
    (K : Type*) [Field K] (ρ : MulAut FreeRankThree →* GL (Fin 1) K) :
    ∃ σ : MulAut FreeRankThree, (¬ ∃ g : FreeRankThree, σ = MulAut.conj g) ∧ ρ σ = 1 := by
  refine ⟨partialConj, not_inner, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have detEqual : Matrix.det (↑(ρ partialConj) : Matrix (Fin 1) (Fin 1) K) =
      Matrix.det (↑(1 : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) := by
    simpa using congrArg Units.val (partialConj_image_det_one K 1 ρ)
  fin_cases i
  fin_cases j
  simpa [Matrix.det_unique] using detEqual

end OuterRankThree

#print axioms OuterRankThree.partialConj_killed_by_commutative_image
#print axioms OuterRankThree.partialConj_image_det_one
#print axioms OuterRankThree.one_dimensional_representation_has_outer_kernel_element
