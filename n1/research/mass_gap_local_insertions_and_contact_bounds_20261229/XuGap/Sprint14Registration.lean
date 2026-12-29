import XuGap.Sprint14Frame
import XuGap.Sprint14OpenSlots

/-! Extract the two physical spin coefficients only after registering
the original two profiles in Local (2). Cutoff-dependent complex spin
weights may satisfy a subpower bound. -/
namespace XuGap.Sprint14

noncomputable section

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

theorem complexRows {F : I → I → V} {L : ℝ} (hf : Rows F L) (z : ℂ) :
    Rows (z • F) (‖z‖ * L) := by
  intro u v hu hv
  have e : test (z • F) u v = z • test F u v := by
    simp only [test, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [smul_comm]
  rw [e, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf u v hu hv) (norm_nonneg _)

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem sumRows {ι : Type*} (s : Finset ι) (F : ι → I → I → V) (L : ι → ℝ)
    (hf : ∀ i, Rows (F i) (L i)) : Rows (∑ i ∈ s, F i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u v _ _; simp [test]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact rowsPlus (hf i) ih

/-- The two open spin indices are summed. The two color-frame columns
and the deterministic products fᵢ bⱼ remain in the rows T. -/
def spinPair (u v : Spin → ℂ) (T : Spin × Spin → I → I → V) :=
  ∑ ij : Spin × Spin, (u ij.1 * v ij.2) • T ij

theorem spinRows {a K C η ε : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (u v : Spin → ℂ) (T : Spin × Spin → I → I → V)
    (hu : ∀ i, ‖u i‖ ≤ K * a ^ (-ε)) (hv : ∀ j, ‖v j‖ ≤ K * a ^ (-ε))
    (ht : ∀ ij, Rows (fun x y => (a ^ (5 : ℝ)) • T ij x y) (C * a ^ (4/5 - η))) :
    Rows (fun x y => (a ^ (5 : ℝ)) • spinPair u v T x y)
      (16*K^2*C * a ^ (4/5 - (η + 2*ε))) := by
  let W (ij : Spin × Spin) := u ij.1 * v ij.2
  let G (ij : Spin × Spin) := fun x y => (a ^ (5 : ℝ)) • T ij x y
  let price := (K * a ^ (-ε))^2 * (C * a ^ (4/5 - η))
  have row (ij) : Rows (W ij • G ij) price := by
    intro r s hr hs
    refine (complexRows (ht ij) (W ij) r s hr hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold W
    rw [norm_mul, sq]
    exact mul_le_mul (hu _) (hv _) (norm_nonneg _) ((norm_nonneg _).trans (hu ij.1))
  have h := sumRows Finset.univ _ _ row
  convert h using 1
  · funext x y
    simp only [spinPair, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, W, G]
    exact Finset.sum_congr rfl fun ij _ => smul_comm _ _ _
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_fin]
    unfold price
    rw [show 4/5 - (η + 2*ε) = -ε + -ε + (4/5 - η) by ring,
        Real.rpow_add ha, Real.rpow_add ha]
    push_cast
    ring

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.complexRows
#print axioms XuGap.Sprint14.sumRows
#print axioms XuGap.Sprint14.spinRows
