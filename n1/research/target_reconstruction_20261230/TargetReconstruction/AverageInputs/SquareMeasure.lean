import TargetReconstruction.AverageInputs.SquarePoints

namespace TargetReconstruction.Average.Square
open Paper MeasureTheory Filter Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- Time reflection is an orthogonal transformation. -/
def reversal : Space ≃ₗᵢ[ℝ] Space where
  toFun x := !₂[x 0, x 1, x 2, -x 3]
  invFun x := !₂[x 0, x 1, x 2, -x 3]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]

/-- The affine reflection preserves volume. -/
theorem mirror_equiv (t : ℝ) :
    ∃ e : Space ≃ᵐ Space, MeasurePreserving e ∧ ∀ x, e x = mirror t x := by
  refine ⟨reversal.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.subRight (t • EuclideanSpace.single 3 1)),
    (measurePreserving_sub_right volume _).comp reversal.measurePreserving, fun x => ?_⟩
  change !₂[x 0, x 1, x 2, -x 3] - t • EuclideanSpace.single 3 1 = mirror t x
  unfold mirror TargetReconstruction.flip
  congr 1
  ext i
  fin_cases i <;> simp
  ring

variable {n : ℕ}

/-- Concatenation of two configurations transports product volume to volume. -/
theorem append_integral (F : (Fin (n + n) → Space) → ℂ) :
    (∫ x, F x) = ∫ p : (Fin n → Space) × (Fin n → Space), F (Fin.append p.1 p.2) := by
  have h := volume_preserving_arrowCongr' (finSumFinEquiv (m := n) (n := n))
    (MeasurableEquiv.refl Space) (MeasurePreserving.id volume)
  have g := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n => Space)
  rw [← h.integral_comp', ← g.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun p => congrArg F ?_)
  funext i
  change (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => Space)).symm p
    (finSumFinEquiv.symm i) = _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left]
    rfl
  · rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right]
    rfl

/-- Reflecting and reversing the first configuration preserves the doubled integral. -/
theorem joint_integral (t : ℝ) (F : (Fin (n + n) → Space) → ℂ) :
    (∫ x, F x) = ∫ p : (Fin n → Space) × (Fin n → Space), F (joint t p.1 p.2) := by
  obtain ⟨e, he, em⟩ := mirror_equiv t
  let r := MeasurableEquiv.arrowCongr' (Fin.revPerm (n := n)) e
  have h : MeasurePreserving (r.prodCongr (MeasurableEquiv.refl (Fin n → Space))) :=
    (volume_preserving_arrowCongr' Fin.revPerm e he).prod (MeasurePreserving.id volume)
  rw [append_integral, ← h.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change F (Fin.append (fun i => e (p.1 i.rev)) p.2) = _
  simp only [em, joint]

/-- Fubini turns the integral of all pairings into the squared norm of the average. -/
theorem average_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : (Fin n → Space) → H} (hf : Integrable F) :
    (∫ p : (Fin n → Space) × (Fin n → Space), ⟪F p.1, F p.2⟫_ℂ) =
      ⟪∫ x, F x, ∫ y, F y⟫_ℂ := by
  have hi : Integrable (fun p : (Fin n → Space) × (Fin n → Space) => ⟪F p.1, F p.2⟫_ℂ)
      (volume.prod volume) :=
    (hf.norm.mul_prod hf.norm).mono' (hf.1.comp_fst.inner hf.1.comp_snd)
      (Eventually.of_forall fun p => norm_inner_le_norm _ _)
  refine (integral_prod _ hi).trans ?_
  simp_rw [integral_inner hf]
  exact (integral_congr_ae (Eventually.of_forall fun x =>
    (inner_conj_symm (𝕜 := ℂ) (F x) (∫ y, F y)).symm)).trans (by
      rw [integral_conj, integral_inner hf, inner_conj_symm])

end
end TargetReconstruction.Average.Square
