import HiddenStability
import HiddenStaple

/-! # Comparing the two effective interactions at the same fixed exterior -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
open scoped ContDiff
noncomputable section

def faceSixthNorm (f : SU2 → ℝ) : ℝ := (∫ g, f g ^ 6 ∂haar) ^ ((6:ℝ)⁻¹)

theorem faceSixthNorm_pow (f : SU2 → ℝ) : faceSixthNorm f ^ 6 = ∫ g, f g ^ 6 ∂haar := by
  unfold faceSixthNorm
  simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (show (0:ℝ) ≤ ∫ g, f g ^ 6 ∂haar from integral_nonneg fun _ => by positivity)
    (by decide : (6:ℕ) ≠ 0)

theorem faceSixthNorm_nonneg (f : SU2 → ℝ) : 0 ≤ faceSixthNorm f :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

def unitFace (β : ℝ) (w : SU2 → ℝ) (g : SU2) :=
  hiddenWeight β w g / faceSixthNorm (hiddenWeight β w)

private lemma hidden_integral_mp {p : SU2 → SU2} {f : SU2 → ℝ}
    (hp : MeasurePreserving p haar haar) (hi : Integrable f haar) :
    (∫ g, f (p g) ∂haar) = ∫ g, f g ∂haar := by
  have hm : AEStronglyMeasurable f (Measure.map p haar) := by
    rw [hp.map_eq]; exact hi.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm,hp.map_eq]

variable {N : ℕ+} {β γ : ℝ} {w v : SU2 → ℝ}

theorem starRatio_integral (β : ℝ) (w : SU2 → ℝ) (x : Lattice N) (U : GaugeField (N*2)) :
    starRatio β w x U = ∫ g, (∏ i ∈ hiddenFaces x,
      unitFace β w (plaquette (hiddenMove x g U) i.1 i.2.1 i.2.2)) ∂haar := by
  simp only [starRatio,hiddenStarMean,hiddenStar,unitFace,Finset.prod_div_distrib,
    Finset.prod_const,hiddenFaces_card_eq,faceSixthNorm_pow,integral_div]

private theorem unitFace_moment (hp : 0 < ∫ g, hiddenWeight β w g ^ 6 ∂haar)
    (hb : Measurable (hiddenWeight β w) ∧ ∃ C : ℝ, ∀ g, ‖hiddenWeight β w g‖ ≤ C)
    (hn : ∀ g, 0 ≤ hiddenWeight β w g) (p : SU2 → SU2) (hm : MeasurePreserving p haar haar) :
    Measurable (fun g => unitFace β w (p g)) ∧ (∀ g, 0 ≤ unitFace β w (p g)) ∧
    Integrable (fun g => unitFace β w (p g) ^ 6) haar ∧
    (∫ g, unitFace β w (p g) ^ 6 ∂haar) ≤ 1 := by
  refine ⟨(hb.1.comp hm.measurable).div_const _, fun g => div_nonneg (hn _) (faceSixthNorm_nonneg _),?_⟩
  simp only [unitFace,div_pow,faceSixthNorm_pow]
  have hi := hiddenSix_integrable hb
  refine ⟨(hm.integrable_comp_of_integrable hi).div_const _,?_⟩
  rw [integral_div]
  exact ((congrArg (fun r => r / ∫ g, hiddenWeight β w g ^ 6 ∂haar)
    (hidden_integral_mp hm hi)).trans (div_self hp.ne')).le

theorem starRatio_compare (hp : 0 < ∫ g, hiddenWeight β w g ^ 6 ∂haar)
    (hb : Measurable (hiddenWeight β w) ∧ ∃ C : ℝ, ∀ g, ‖hiddenWeight β w g‖ ≤ C)
    (hn : ∀ g, 0 ≤ hiddenWeight β w g)
    (hp' : 0 < ∫ g, hiddenWeight γ v g ^ 6 ∂haar)
    (hb' : Measurable (hiddenWeight γ v) ∧ ∃ C : ℝ, ∀ g, ‖hiddenWeight γ v g‖ ≤ C)
    (hn' : ∀ g, 0 ≤ hiddenWeight γ v g) (x : Lattice N) (U : GaugeField (N*2)) :
    |starRatio β w x U - starRatio γ v x U| ≤
      6 * faceSixthNorm (fun g => |unitFace β w g - unitFace γ v g|) := by
  let f := fun g => |unitFace β w g - unitFace γ v g|
  have hi : Integrable (fun g => f g ^ 6) haar := by
    apply hiddenSix_integrable
    obtain ⟨C,hC⟩ := hb.2
    obtain ⟨D,hD⟩ := hb'.2
    have ha : Measurable (unitFace β w) := hb.1.div_const _
    have ha' : Measurable (unitFace γ v) := hb'.1.div_const _
    refine ⟨by simpa only [Real.norm_eq_abs,Pi.sub_apply] using (ha.sub ha').norm,
      C / ‖faceSixthNorm (hiddenWeight β w)‖ + D / ‖faceSixthNorm (hiddenWeight γ v)‖,fun g => ?_⟩
    unfold f
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    refine (norm_sub_le ..).trans ?_
    unfold unitFace
    rw [norm_div,norm_div]
    exact add_le_add (div_le_div_of_nonneg_right (hC _) (norm_nonneg _))
      (div_le_div_of_nonneg_right (hD _) (norm_nonneg _))
  by_contra! h
  obtain ⟨d,hd,hh⟩ := exists_between (show faceSixthNorm f <
      |starRatio β w x U - starRatio γ v x U| / 6 by
        rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 6),mul_comm]; exact h)
  have hd' := (faceSixthNorm_nonneg f).trans_lt hd
  have h₆ := pow_le_pow_left₀ (faceSixthNorm_nonneg f) hd.le 6
  rw [faceSixthNorm_pow] at h₆
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 6),mul_comm,starRatio_integral,starRatio_integral] at hh
  let P := fun (i : Lattice (N*2) × Fin 4 × Fin 4) (g : SU2) =>
    plaquette (hiddenMove x g U) i.1 i.2.1 i.2.2
  apply hh.not_ge
  refine six_integral_change (hiddenFaces x) (hiddenFaces_card_eq x)
    (fun i g => unitFace β w (P i g)) (fun i g => unitFace γ v (P i g))
    (fun i h => unitFace_moment hp hb hn (P i) (hiddenMove_face_haar U h))
    (fun i h => unitFace_moment hp' hb' hn' (P i) (hiddenMove_face_haar U h)) hd' ?_
  intro i h
  have hm : MeasurePreserving (P i) haar haar := hiddenMove_face_haar U h
  simp only [div_pow]
  refine ⟨(hm.integrable_comp_of_integrable hi).div_const _,?_⟩
  rw [integral_div]
  exact (div_le_one (pow_pos hd' 6)).mpr ((hidden_integral_mp hm hi).trans_le h₆)

theorem starRatio_smooth_sharp (β : ℝ) (hw : IsCutoff w) {t : ℝ} (ht : 0 < t)
    (b : ℝ) {p : ℝ → ℝ} (h : ContDiff ℝ ∞ p) (x : Lattice N) (U : GaugeField (N*2)) :
    |starRatio β w x U - starRatio 0 (actionCutoff t b p) x U| ≤
      6 * faceSixthNorm (fun g => |unitFace β w g - unitFace 0 (actionCutoff t b p) g|) :=
  starRatio_compare (hiddenSix_smooth β hw).2 (hiddenWeight_bounded β hw)
    (hiddenWeight_nonneg β hw) (hiddenSix_sharp b h ht).2 (hiddenWeight_action_bounded 0 t b h)
    (hiddenWeight_action_nonneg 0 t b p) x U

end
end Paper.Occupied
