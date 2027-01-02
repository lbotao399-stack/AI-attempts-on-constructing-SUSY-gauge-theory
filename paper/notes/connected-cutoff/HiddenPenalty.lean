import HiddenEliminate
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A sharp two-face remainder for the six-factor AM–GM inequality -/

set_option autoImplicit false
namespace Paper.Occupied
variable {ι : Type*} (s : Finset ι) (hs : s.card = 6)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
include hs hf

private theorem six_mean_aux (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hwf : (∏ i ∈ s, w i) = (∏ i ∈ s, f i) ^ 6) :
    (∏ i ∈ s, f i) ≤ (∑ i ∈ s, w i) / 6 := by
  have h₆ : (∑ _i ∈ s, (1 : ℝ)) = ((6 : ℕ) : ℝ) := by simp [hs]
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1) w (fun _ _ => zero_le_one)
    (by rw [h₆]; norm_num) hw
  simp only [Real.rpow_one, one_mul, h₆, hwf] at h
  rw [Real.pow_rpow_inv_natCast (Finset.prod_nonneg hf) (by decide : (6 : ℕ) ≠ 0)] at h
  simpa using h

theorem six_mean :
    (∏ i ∈ s, f i) ≤ (∑ i ∈ s, f i ^ 6) / 6 :=
  six_mean_aux s hs f hf (fun i => f i ^ 6) (fun i hi => pow_nonneg (hf i hi) _)
    (Finset.prod_pow s 6 f)

/-- Replace the two selected sixth powers by their common geometric mean.
The product stays fixed and the sum drops by exactly the square of the
difference of the cubes. The formula also holds when the faces coincide. -/
theorem six_mean_gap_sharp {p q : ι} (hp : p ∈ s) (hq : q ∈ s) :
    (∏ i ∈ s, f i) + (f p ^ 3 - f q ^ 3) ^ 2 / 6 ≤ (∑ i ∈ s, f i ^ 6) / 6 := by
  classical
  by_cases he : p = q
  · subst q
    simpa using six_mean s hs f hf
  have hq' : q ∈ s.erase p := Finset.mem_erase.mpr ⟨Ne.symm he, hq⟩
  let t := (s.erase p).erase q
  have hpairs (g : ι → ℝ) :
      (∏ i ∈ s, g i) = g p * (g q * ∏ i ∈ t, g i) := by
    unfold t
    rw [Finset.mul_prod_erase _ g hq', Finset.mul_prod_erase _ g hp]
  have hsums (g : ι → ℝ) :
      (∑ i ∈ s, g i) = g p + (g q + ∑ i ∈ t, g i) := by
    unfold t
    rw [Finset.add_sum_erase _ g hq', Finset.add_sum_erase _ g hp]
  let w := fun i => if i = p ∨ i = q then f p ^ 3 * f q ^ 3 else f i ^ 6
  have hpw : w p = f p ^ 3 * f q ^ 3 := if_pos (Or.inl rfl)
  have hqw : w q = f p ^ 3 * f q ^ 3 := if_pos (Or.inr rfl)
  have hrest : ∀ i ∈ t, w i = f i ^ 6 := by
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_erase.mp hi
    exact if_neg (not_or.mpr ⟨(Finset.mem_erase.mp hi₂).1, hi₁⟩)
  have hw : ∀ i ∈ s, 0 ≤ w i := by
    intro i hi
    unfold w
    split
    · exact mul_nonneg (pow_nonneg (hf p hp) _) (pow_nonneg (hf q hq) _)
    · exact pow_nonneg (hf i hi) _
  have hprod : (∏ i ∈ s, w i) = (∏ i ∈ s, f i) ^ 6 := by
    rw [← Finset.prod_pow, hpairs w, hpairs (fun i => f i ^ 6),
      hpw, hqw, Finset.prod_congr rfl hrest]
    ring
  have hsum : (∑ i ∈ s, w i) + (f p ^ 3 - f q ^ 3) ^ 2 = ∑ i ∈ s, f i ^ 6 := by
    rw [hsums w, hsums (fun i => f i ^ 6), hpw, hqw, Finset.sum_congr rfl hrest]
    ring
  linarith only [six_mean_aux s hs f hf w hw hprod, hsum]

theorem six_mean_gap {p q : ι} (hp : p ∈ s) (hq : q ∈ s) :
    (∏ i ∈ s, f i) + (f p ^ 3 - f q ^ 3) ^ 2 / 36 ≤ (∑ i ∈ s, f i ^ 6) / 6 := by
  linarith only [six_mean_gap_sharp s hs f hf hp hq, sq_nonneg (f p ^ 3 - f q ^ 3)]

end Paper.Occupied

/-! # Haar law of each of the six plaquettes at a hidden link

The six marginal laws are uniform. They all use the same Haar variable.
On a flat star the product of their Wilson factors is one sixth power.
-/
set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff

private theorem hidden_haar_inv : MeasurePreserving (Inv.inv : SU2 → SU2) haar haar := by
  haveI : haar.IsMulRightInvariant := ⟨fun g => (haar_right g).map_eq⟩
  haveI : haar.IsInvInvariant := by
    constructor
    apply Eq.symm
    refine (Measure.haarMeasure_eq_iff (⊤ : TopologicalSpace.PositiveCompacts SU2) _).2 ?_
    change (Measure.map Inv.inv haar) Set.univ = 1
    rw [Measure.map_apply measurable_inv MeasurableSet.univ]
    simp
  exact Measure.measurePreserving_inv _

variable {N : ℕ+} {x : Lattice N} {p : Lattice (N*2) × Fin 4 × Fin 4}
    {w : SU2 → ℝ}

/-- The two orientations of the affected link, in the order of the
actual Wilson plaquette. In the second case the inverse is conjugated
by the outgoing transverse link. -/
theorem hiddenMove_face_action (U : GaugeField (N*2)) (hp : p ∈ hiddenFaces x) :
    (∀ g, plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2 = g * plaquette U p.1 p.2.1 p.2.2) ∨
    (∀ g, plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2 =
      plaquette U p.1 p.2.1 p.2.2 * (U (p.1,p.2.2) * g⁻¹ * (U (p.1,p.2.2))⁻¹)) := by
  obtain ⟨y,i,j⟩ := p
  obtain ⟨rfl,hj,h⟩ := mem_hiddenFaces.mp hp
  have ne (v : Lattice (N*2)) : (v,j) ≠ hiddenLink x :=
    fun e => hj.ne' (congrArg Prod.snd e)
  rcases h with h | h
  · left
    intro g
    have hh : (y,0) = hiddenLink x := Prod.ext h rfl
    have hn : (y + unitStep j,0) ≠ hiddenLink x :=
      fun k => hiddenFaces_not_both x x y 0 j ⟨hh,k⟩
    have he : hiddenMove x g U (y,0) = g * U (y,0) := by simp only [hiddenMove,if_pos hh]
    simp only [plaquette,hiddenMove_else _ (ne _),hiddenMove_else _ hn,he,mul_assoc]
  · right
    intro g
    have hh : (y + unitStep j,0) = hiddenLink x := Prod.ext h rfl
    have hn : (y,0) ≠ hiddenLink x :=
      fun k => hiddenFaces_not_both x x y 0 j ⟨k,hh⟩
    have he : hiddenMove x g U (y + unitStep j,0) = g * U (y + unitStep j,0) := by
      simp only [hiddenMove,if_pos hh]
    simp only [plaquette,hiddenMove_else _ (ne _),hiddenMove_else _ hn,he]
    group

theorem hiddenMove_face_haar (U : GaugeField (N*2)) (hp : p ∈ hiddenFaces x) :
    MeasurePreserving (fun g => plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2) haar haar := by
  rcases hiddenMove_face_action U hp with h | h
  · simp_rw [h]
    exact haar_right _
  · simp_rw [h]
    let A := U (p.1,p.2.2)
    let P := plaquette U p.1 p.2.1 p.2.2
    exact (measurePreserving_mul_left haar P).comp
      ((haar_right A⁻¹).comp ((measurePreserving_mul_left haar A).comp hidden_haar_inv))

private theorem size_mul_diff_left (a b : SU2) : |size (a*b) - size a| ≤ size b := by
  have h := size_mul (a*b) b⁻¹
  rw [mul_assoc,mul_inv_cancel,mul_one,size_inv] at h
  exact abs_le.mpr ⟨by linarith only [h],by linarith only [size_mul a b]⟩

private theorem size_mul_diff_right (a b : SU2) : |size (a*b) - size b| ≤ size a := by
  have h := size_mul a⁻¹ (a*b)
  rw [← mul_assoc,inv_mul_cancel,one_mul,size_inv] at h
  exact abs_le.mpr ⟨by linarith only [h],by linarith only [size_mul a b]⟩

theorem hiddenMove_face_size (U : GaugeField (N*2)) (hp : p ∈ hiddenFaces x) (g : SU2) :
    |size (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2) - size g| ≤
      size (plaquette U p.1 p.2.1 p.2.2) := by
  rcases hiddenMove_face_action U hp with h | h
  · rw [h]
    exact size_mul_diff_left _ _
  · rw [h]
    simpa only [size_conj,size_inv] using
      size_mul_diff_right (plaquette U p.1 p.2.1 p.2.2)
        (U (p.1,p.2.2) * g⁻¹ * (U (p.1,p.2.2))⁻¹)

theorem hiddenMove_face_size_flat (U : GaugeField (N*2)) (hp : p ∈ hiddenFaces x)
    (h0 : plaquette U p.1 p.2.1 p.2.2 = 1) (g : SU2) :
    size (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2) = size g := by
  rcases hiddenMove_face_action U hp with h | h
  · rw [h,h0,mul_one]
  · rw [h,h0,one_mul,size_conj,size_inv]

theorem hiddenWeight_of_size_eq (β : ℝ) (hw : IsCutoff w) {a b : SU2}
    (hab : size a = size b) : hiddenWeight β w a = hiddenWeight β w b := by
  have he := congrArg (fun t : ℝ => t^2) hab
  change size a ^ 2 = size b ^ 2 at he
  rw [← port_chord,← port_chord,YM.CF.SU.group.chord_price,YM.CF.SU.group.chord_price,
    port_price,port_price] at he
  have ht : (Matrix.trace a.val).re = (Matrix.trace b.val).re := by linarith only [he]
  obtain ⟨f,_,hf⟩ := hw.smooth
  rw [hiddenWeight,hiddenWeight,hf a,hf b,ht]

theorem hiddenMove_face_weight_flat (β : ℝ) (hw : IsCutoff w)
    (U : GaugeField (N*2)) (hp : p ∈ hiddenFaces x)
    (h0 : plaquette U p.1 p.2.1 p.2.2 = 1) (g : SU2) :
    hiddenWeight β w (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2) = hiddenWeight β w g :=
  hiddenWeight_of_size_eq β hw (hiddenMove_face_size_flat U hp h0 g)

theorem hiddenStar_flat (β : ℝ) (hw : IsCutoff w) (U : GaugeField (N*2))
    (h0 : ∀ p ∈ hiddenFaces x, plaquette U p.1 p.2.1 p.2.2 = 1) (g : SU2) :
    hiddenStar β w x (hiddenMove x g U) = hiddenWeight β w g ^ 6 := by
  calc
    _ = ∏ _p ∈ hiddenFaces x, hiddenWeight β w g :=
      Finset.prod_congr rfl fun p hp => hiddenMove_face_weight_flat β hw U hp (h0 p hp) g
    _ = _ := by rw [Finset.prod_const,hiddenFaces_card_eq]

theorem hiddenStarMean_flat (β : ℝ) (hw : IsCutoff w) (U : GaugeField (N*2))
    (h0 : ∀ p ∈ hiddenFaces x, plaquette U p.1 p.2.1 p.2.2 = 1) :
    hiddenStarMean β w x U = ∫ g, hiddenWeight β w g ^ 6 ∂haar :=
  integral_congr_ae (ae_of_all _ (hiddenStar_flat β hw U h0))

end Paper.Occupied
end

/-! # Sixth moment of one face under normalized Haar measure

The continuous regulator and the sharp wall both give a finite, strictly
positive sixth moment. Only a neighbourhood of the identity is used for
positivity. No bound on either coupling or upper bound on the radius is needed. -/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open ConnectedCutoff MeasureTheory Filter
open scoped ContDiff Topology Matrix.Norms.L2Operator

variable {w : SU2 → ℝ} {t : ℝ} {f : ℝ → ℝ}

private theorem hiddenSix_trace_continuous :
    Continuous (fun g : SU2 => (Matrix.trace g.val).re) :=
  Complex.continuous_re.comp (Continuous.matrix_trace continuous_subtype_val)

private theorem hiddenSix_size_continuous : Continuous size := by
  unfold size
  exact (continuous_subtype_val.sub continuous_const).norm

theorem hiddenWeight_continuous_of (β : ℝ) (hw : Continuous w) :
    Continuous (hiddenWeight β w) :=
  (Real.continuous_exp.comp (continuous_const.mul hiddenSix_trace_continuous)).mul hw

theorem hiddenWeight_nonneg_of (β : ℝ) (hw : ∀ g, 0 ≤ w g) (g : SU2) :
    0 ≤ hiddenWeight β w g :=
  mul_nonneg (Real.exp_pos _).le (hw g)

theorem hiddenWeight_nonneg (β : ℝ) (hw : IsCutoff w) (g : SU2) :
    0 ≤ hiddenWeight β w g :=
  hiddenWeight_nonneg_of β hw.nonneg g

theorem hiddenWeight_bounded (β : ℝ) (hw : IsCutoff w) :
    Measurable (hiddenWeight β w) ∧ ∃ C : ℝ, ∀ g, ‖hiddenWeight β w g‖ ≤ C := by
  have hc := hiddenWeight_continuous_of β hw.continuous
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.measurable,C,fun g => hC g (Set.mem_univ g)⟩

theorem hiddenWeight_action_nonneg (β t b : ℝ) (f : ℝ → ℝ) (g : SU2) :
    0 ≤ hiddenWeight β (actionCutoff t b f) g := by
  apply hiddenWeight_nonneg_of
  intro a
  unfold actionCutoff
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem hiddenWeight_action_bounded (β t b : ℝ) (hf : ContDiff ℝ ∞ f) :
    Measurable (hiddenWeight β (actionCutoff t b f)) ∧
      ∃ C : ℝ, ∀ g, ‖hiddenWeight β (actionCutoff t b f) g‖ ≤ C := by
  let W := hiddenWeight β (fun g => Real.exp (-b * f (Matrix.trace g.val).re))
  have hc : Continuous W :=
    hiddenWeight_continuous_of β (Real.continuous_exp.comp
      (continuous_const.mul (hf.continuous.comp hiddenSix_trace_continuous)))
  let A := {g : SU2 | size g ≤ t}
  have hm : MeasurableSet A :=
    (isClosed_le hiddenSix_size_continuous continuous_const).measurableSet
  have he : hiddenWeight β (actionCutoff t b f) = A.indicator W := by
    funext g
    by_cases hg : size g ≤ t
    · rw [Set.indicator_of_mem (show g ∈ A from hg)]
      simp only [W,hiddenWeight,actionCutoff,if_pos hg]
    · rw [Set.indicator_of_notMem (show g ∉ A from hg)]
      simp only [hiddenWeight,actionCutoff,if_neg hg,mul_zero]
  rw [he]
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable.indicator hm,C,fun g => ?_⟩
  by_cases hg : g ∈ A
  · rw [Set.indicator_of_mem hg]
    exact hC g (Set.mem_univ g)
  · rw [Set.indicator_of_notMem hg,norm_zero]
    exact (norm_nonneg _).trans (hC g (Set.mem_univ g))

theorem hiddenSix_integrable {W : SU2 → ℝ}
    (h : Measurable W ∧ ∃ C : ℝ, ∀ g, ‖W g‖ ≤ C) :
    Integrable (fun g => W g ^ 6) haar := by
  obtain ⟨hm,C,hC⟩ := h
  refine Integrable.of_bound (hm.pow_const (6 : ℕ)).aestronglyMeasurable (C^6)
    (ae_of_all _ fun g => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC g) 6

theorem hiddenSix_pos {W : SU2 → ℝ}
    (hi : Integrable (fun g => W g ^ 6) haar)
    (hp : ∀ᶠ g in 𝓝 (1 : SU2), 0 < W g) :
    0 < ∫ g, W g ^ 6 ∂haar := by
  have hn : (0 : SU2 → ℝ) ≤ fun g => W g ^ 6 := by
    intro g
    change 0 ≤ W g ^ 6
    positivity
  rw [integral_pos_iff_support_of_nonneg hn hi]
  apply Measure.measure_pos_of_mem_nhds _ (x := (1 : SU2))
  filter_upwards [hp] with g hg
  exact (pow_pos hg 6).ne'

theorem hiddenSix_smooth (β : ℝ) (hw : IsCutoff w) :
    Integrable (fun g => hiddenWeight β w g ^ 6) haar ∧
      0 < ∫ g, hiddenWeight β w g ^ 6 ∂haar := by
  have hi := hiddenSix_integrable (hiddenWeight_bounded β hw)
  refine ⟨hi,hiddenSix_pos hi ?_⟩
  filter_upwards [(hw.continuous.continuousAt (x := 1)).eventually
    (lt_mem_nhds hw.one)] with g hg
  exact mul_pos (Real.exp_pos _) hg

theorem hiddenSix_action (β b : ℝ) (hf : ContDiff ℝ ∞ f) (ht : 0 < t) :
    Integrable (fun g => hiddenWeight β (actionCutoff t b f) g ^ 6) haar ∧
      0 < ∫ g, hiddenWeight β (actionCutoff t b f) g ^ 6 ∂haar := by
  have hi := hiddenSix_integrable (hiddenWeight_action_bounded β t b hf)
  refine ⟨hi,hiddenSix_pos hi ?_⟩
  have h1 : size (1 : SU2) < t := by simpa [size] using ht
  filter_upwards [(hiddenSix_size_continuous.continuousAt (x := 1)).eventually
    (gt_mem_nhds h1)] with g hg
  have hgt : size g < t := hg
  rw [hiddenWeight,actionCutoff,if_pos hgt.le]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem hiddenSix_sharp (b : ℝ) (hf : ContDiff ℝ ∞ f) (ht : 0 < t) :
    Integrable (fun g => hiddenWeight 0 (actionCutoff t b f) g ^ 6) haar ∧
      0 < ∫ g, hiddenWeight 0 (actionCutoff t b f) g ^ 6 ∂haar :=
  hiddenSix_action 0 b hf ht

end Paper.Occupied
end
/-! # The disjoint link integrals are maximal on flat stars -/
namespace Paper.Occupied
open ConnectedCutoff MeasureTheory
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 1400000 in
theorem hidden_six_penalty {ι : Type*} (s : Finset ι) (hs : s.card = 6)
    (P : ι → SU2 → SU2) (hP : ∀ i ∈ s, MeasurePreserving (P i) haar haar)
    {W : SU2 → ℝ} (hw : Measurable W) (hn : ∀ a, 0 ≤ W a)
    (hi : Integrable (fun g => W g ^ 6) haar) {p q : ι} (hp : p ∈ s) (hq : q ∈ s) :
    (∫ g, (∏ i ∈ s, W (P i g)) ∂haar) +
      (∫ g, (W (P p g)^3 - W (P q g)^3)^2 ∂haar) / 6 ≤ ∫ g, W g ^ 6 ∂haar := by
  let y := fun i g => W (P i g)
  let F := fun g => ∏ i ∈ s, y i g
  let E := fun g => (y p g ^ 3 - y q g ^ 3)^2 / 6
  let A := fun g => (∑ i ∈ s, y i g ^ 6) / 6
  have hy (i) (h : i ∈ s) : Measurable (y i) := hw.comp (hP i h).measurable
  have h₆ (i) (h : i ∈ s) : Integrable (fun g => y i g ^ 6) haar :=
    (hP i h).integrable_comp_of_integrable hi
  have hA : Integrable A haar := (integrable_finsetSum s h₆).div_const _
  have hf (g) : 0 ≤ F g := Finset.prod_nonneg fun _ _ => hn _
  have he (g) : 0 ≤ E g := div_nonneg (sq_nonneg _) (by norm_num)
  have h (g) : F g + E g ≤ A g :=
    six_mean_gap_sharp s hs (fun i => y i g) (fun _ _ => hn _) hp hq
  have hF : Integrable F haar := by
    refine hA.mono' (Finset.measurable_prod s hy).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (hf g)]
    exact (le_add_of_nonneg_right (he g)).trans (h g)
  have hE : Integrable E haar := by
    have hm : Measurable E := by
      unfold E
      have h₁ := hy p hp
      have h₂ := hy q hq
      fun_prop
    refine hA.mono' hm.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (he g)]
    exact (le_add_of_nonneg_left (hf g)).trans (h g)
  have hsix (i) (h : i ∈ s) :
      (∫ g, y i g ^ 6 ∂haar) = ∫ g, W g ^ 6 ∂haar := by
    have hm : AEStronglyMeasurable (fun g => W g ^ 6) (Measure.map (P i) haar) := by
      rw [(hP i h).map_eq]
      exact hi.aestronglyMeasurable
    exact (integral_map (hP i h).measurable.aemeasurable hm).symm.trans
      (by rw [(hP i h).map_eq])
  rw [← integral_div]
  change (∫ g, F g ∂haar) + (∫ g, E g ∂haar) ≤ _
  rw [← integral_add hF hE]
  refine (integral_mono (hF.add hE) hA h).trans_eq ?_
  unfold A
  rw [integral_div,integral_finsetSum _ h₆,Finset.sum_congr rfl hsix,Finset.sum_const,hs,
    nsmul_eq_mul]
  push_cast
  ring

variable {N : ℕ+} {β : ℝ} {w : SU2 → ℝ} {x : Lattice N}
    {p q : Lattice (N*2) × Fin 4 × Fin 4}

theorem hiddenStarMean_penalty (hm : Measurable (hiddenWeight β w))
    (hn : ∀ g, 0 ≤ hiddenWeight β w g)
    (hi : Integrable (fun g => hiddenWeight β w g ^ 6) haar)
    (U : GaugeField (N*2)) (hp : p ∈ hiddenFaces x) (hq : q ∈ hiddenFaces x) :
    hiddenStarMean β w x U +
      (∫ g, (hiddenWeight β w (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2)^3 -
        hiddenWeight β w (plaquette (hiddenMove x g U) q.1 q.2.1 q.2.2)^3)^2 ∂haar) / 6 ≤
        ∫ g, hiddenWeight β w g ^ 6 ∂haar :=
  hidden_six_penalty (hiddenFaces x) (hiddenFaces_card_eq x)
    (fun i g => plaquette (hiddenMove x g U) i.1 i.2.1 i.2.2)
    (fun _ h => hiddenMove_face_haar U h) hm hn hi hp hq

theorem hiddenStarMean_interval (hm : Measurable (hiddenWeight β w))
    (hn : ∀ g, 0 ≤ hiddenWeight β w g)
    (hi : Integrable (fun g => hiddenWeight β w g ^ 6) haar)
    (x : Lattice N) (U : GaugeField (N*2)) :
    0 ≤ hiddenStarMean β w x U ∧
      hiddenStarMean β w x U ≤ ∫ g, hiddenWeight β w g ^ 6 ∂haar := by
  refine ⟨integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => hn _,?_⟩
  have h := hiddenStarMean_penalty hm hn hi U (hiddenFaces_mem x) (hiddenFaces_mem x)
  simpa only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    integral_zero,zero_div,add_zero] using h

def starRatio (β : ℝ) (w : SU2 → ℝ) (x : Lattice N) (U : GaugeField (N*2)) :=
  hiddenStarMean β w x U / (∫ g, hiddenWeight β w g ^ 6 ∂haar)

theorem starRatio_smooth (β : ℝ) (hw : IsCutoff w) (x : Lattice N) (U : GaugeField (N*2)) :
    starRatio β w x U ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hi,hp⟩ := hiddenSix_smooth β hw
  obtain ⟨ha,hb⟩ := hiddenStarMean_interval (hiddenWeight_bounded β hw).1
    (hiddenWeight_nonneg β hw) hi x U
  exact ⟨div_nonneg ha hp.le, (div_le_one hp).mpr hb⟩

theorem starRatio_sharp {t : ℝ} (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : 0 < t) (x : Lattice N) (U : GaugeField (N*2)) :
    starRatio 0 (actionCutoff t b f) x U ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hi,hp⟩ := hiddenSix_sharp b hf ht
  obtain ⟨ha,hb⟩ := hiddenStarMean_interval (hiddenWeight_action_bounded 0 t b hf).1
    (hiddenWeight_action_nonneg 0 t b f) hi x U
  exact ⟨div_nonneg ha hp.le, (div_le_one hp).mpr hb⟩

end
end Paper.Occupied
