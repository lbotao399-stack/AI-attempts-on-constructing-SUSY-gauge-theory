import XuGap.ActualOriginalPositiveColumn
import XuGap.ActualFiniteBandUltralimitNativeProductBlock
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (hp : ∀ i, 0 < e i)
omit [CompleteSpace H] in
include hp in
theorem originalPlateau_cut (n i : ℕ) :
    S.cut (e i*(n+2:ℕ))*S.read (auxSymbol (upperEnergyRamp n 0) (e i)) =
      S.read (auxSymbol (upperEnergyRamp n 0) (e i)) := by
  change S.read (energySymbol (e i*(n+2:ℕ)))*S.read (auxSymbol (upperEnergyRamp n 0) (e i)) = _
  rw [← S.mul (energySymbol_bounded _) (auxSymbol_bounded (upperEnergyRamp_bounded n 0) _)]
  congr 1
  funext p
  by_cases h : p.1 ≤ e i*(n+2:ℕ)
  · simp only [energySymbol,h,if_true,one_mul]
  · have ht : (n:ℝ)+1 ≤ (((e i)⁻¹:ℝ) • p).1 := by
      have h' : e i*((n:ℝ)+2) < p.1 := by simpa using lt_of_not_ge h
      change (n:ℝ)+1 ≤ (e i)⁻¹*p.1
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ (hp i)).2
      nlinarith [hp i]
    have hz := upperEnergyRamp_zero n 0 (((e i)⁻¹:ℝ) • p) (by simpa using ht)
    rw [energySymbol,if_neg h,zero_mul]
    exact hz.symm

omit [CompleteSpace H] in
include hp in
theorem originalPlateau_cut_right (n i : ℕ) :
    S.read (auxSymbol (upperEnergyRamp n 0) (e i))*S.cut (e i*(n+2:ℕ)) =
      S.read (auxSymbol (upperEnergyRamp n 0) (e i)) := by
  have hc : S.read (auxSymbol (upperEnergyRamp n 0) (e i))*S.cut (e i*(n+2:ℕ)) =
      S.cut (e i*(n+2:ℕ))*S.read (auxSymbol (upperEnergyRamp n 0) (e i)) := by
    change S.read _ * S.read _ = S.read _ * S.read _
    rw [← S.mul (auxSymbol_bounded (upperEnergyRamp_bounded n 0) _) (energySymbol_bounded _),
      ← S.mul (energySymbol_bounded _) (auxSymbol_bounded (upperEnergyRamp_bounded n 0) _)]
    exact congrArg S.read (funext fun _ => mul_comm _ _)
  rw [hc,originalPlateau_cut S e hp]

omit [CompleteSpace H] in
include hp in
theorem originalPlateau_lower (n i : ℕ) :
    S.read (auxSymbol (upperEnergyRamp n 0) (e i))*S.cut (e i*n) = S.cut (e i*n) := by
  change S.read (auxSymbol (upperEnergyRamp n 0) (e i))*S.read (energySymbol (e i*n)) = _
  rw [← S.mul (auxSymbol_bounded (upperEnergyRamp_bounded n 0) _) (energySymbol_bounded _)]
  congr 1
  funext p
  by_cases h : p.1 ≤ e i*n
  · have ht : (((e i)⁻¹:ℝ) • p).1 ≤ n := by
      change (e i)⁻¹*p.1 ≤ n
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ (hp i)).2
      simpa [mul_comm] using h
    simp only [energySymbol,h,if_true,auxSymbol,upperEnergyRamp_one n 0 _ ht,mul_one]
  · simp [energySymbol,h]

omit [CompleteSpace H] in
include hp in
theorem originalPlateau_tail_bound (Q : H →L[ℂ] H) (n i : ℕ) (K : ℝ)
    (hQ : ‖Q-S.cut (e i*n)*Q‖ ≤ K/(1+(n:ℝ))) :
    ‖S.read (auxSymbol (upperEnergyRamp n 0) (e i))*Q-Q‖ ≤ 2*K/(1+(n:ℝ)) := by
  let A := S.read (auxSymbol (upperEnergyRamp n 0) (e i))
  let P := S.cut (e i*n)
  have hAP : A*P=P := originalPlateau_lower S e hp n i
  have hnormA : ‖A‖ ≤ 1 := S.cost (auxSymbol_bounded (upperEnergyRamp_bounded n 0) _) 1
    (fun p => upperEnergyRamp_bounds n 0 _)
  have heq : A*Q-Q = (A-1)*(Q-P*Q) := by
    rw [sub_mul,mul_sub,one_mul,← mul_assoc,hAP]
    abel
  rw [heq]
  refine (norm_mul_le _ _).trans ?_
  have hOne : ‖(1:H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hA : ‖A-1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  exact (mul_le_mul hA hQ (norm_nonneg _) (by norm_num)).trans_eq (by ring)

variable (F G : ℕ → Module.End ℂ S.resolution.smooth)
    (h : ∀ (i : ℕ) (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ = ⟪(x:H),(G i y:H)⟫_ℂ)
    (hF : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ C*‖v‖)
    (hFt : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖)
    (hG : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e G l m i v‖ ≤ C*‖v‖)
    (hGt : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e G n m i v-originalNativeFieldBlock S e G k m i v‖ ≤ δ*‖v‖)
include h hp in
theorem originalNativePlateauProduct_exact (m n i : ℕ) (C : ℝ)
    (hC : ∀ i v, ‖originalUncutColumn S e G m i v‖ ≤ C*‖v‖) :
    (nativePlateauProductBlock S e (actualOriginalNativeBlocks S e he F hF hFt)
      (actualOriginalNativeBlocks S e he G hG hGt) m n m).data i =
      ContinuousLinearMap.adjoint (originalBoundedColumn S e G m C hC i) *
        (S.read (auxSymbol (upperEnergyRamp n 0) (e i))*originalBoundedColumn S e G m C hC i) := by
  let B := actualOriginalNativeBlocks S e he F hF hFt
  let D := actualOriginalNativeBlocks S e he G hG hGt
  let Q := originalBoundedColumn S e G m C hC i
  let P := S.cut (e i*(n+2:ℕ))
  let A := S.read (auxSymbol (upperEnergyRamp n 0) (e i))
  have h1 : B.data m (n+2) i = ContinuousLinearMap.adjoint Q * P := by
    ext v
    change originalNativeFieldBlock S e F m (n+2) i v =
      ContinuousLinearMap.adjoint Q (P v)
    exact (originalBoundedColumn_adjoint S e F G h m (n+2) i C hC v).symm
  have h2 : D.data (n+2) m i = P * Q := by
    ext v
    rfl
  change B.data m (n+2) i*(A*D.data (n+2) m i) = _
  rw [h1,h2,mul_assoc,← mul_assoc A P]
  have ha : A*P=A := originalPlateau_cut_right S e hp n i
  have hb : P*A=A := originalPlateau_cut S e hp n i
  rw [ha,← mul_assoc P A,hb]

#print axioms XuGap.ActualUltraPreHilbert.originalPlateau_lower
#print axioms XuGap.ActualUltraPreHilbert.originalPlateau_tail_bound
#print axioms XuGap.ActualUltraPreHilbert.originalPlateau_cut
#print axioms XuGap.ActualUltraPreHilbert.originalPlateau_cut_right
#print axioms XuGap.ActualUltraPreHilbert.originalNativePlateauProduct_exact
end ActualUltraPreHilbert
end XuGap
