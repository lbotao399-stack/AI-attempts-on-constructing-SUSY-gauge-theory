import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Propagation of finite-period trace positivity

On the positive set of the ratio, apply the fundamental theorem
to its normalized logarithm. The ratio times an integrating factor
has countable image even in the presence of a closed countable set
of exceptional reference parameters. Continuity on the whole interval
therefore makes the product constant.
-/
set_option autoImplicit false
namespace Paper
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- Deficit in the physical volume normalization. -/
def energyTraceDeficit (V : ℝ) (r : ℝ → ℝ) (x : ℝ) : ℝ := -V⁻¹ * Real.log (r x)

private theorem energy_const_image {a b : ℝ} {P : ℝ → ℝ} (h : ContinuousOn P (Icc a b))
    (hs : (P '' Icc a b).Countable) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    P x = P y := by
  have hle (z t : ℝ) (hz : z ∈ Icc a b) (ht : t ∈ Icc a b) : P t ≤ P z := by
    have hm := (hs.mono (isPreconnected_Icc.intermediate_value hz ht h)).measure_zero volume
    rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at hm
    exact sub_nonpos.mp hm
  exact le_antisymm (hle y x hy hx) (hle x y hx hy)

private theorem energy_ac_of_increments {a b : ℝ} (hab : a ≤ b) {u g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hu : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, u y - u x = ∫ t in x..y, g t) :
    AbsolutelyContinuousOnInterval u a b := by
  let A (x : ℝ) := ∫ t in a..x, g t
  have hA : AbsolutelyContinuousOnInterval A a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have he (x : ℝ) (hx : x ∈ uIcc a b) : u x - u a = A x := by
    rw [uIcc_of_le hab] at hx
    exact hu a (left_mem_Icc.mpr hab) x hx
  rw [absolutelyContinuousOnInterval_iff] at hA ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hA ε hε
  refine ⟨δ,hδ,fun E hE hd => ?_⟩
  refine lt_of_eq_of_lt (Finset.sum_congr rfl ?_) (h E hE hd)
  intro i hi
  rw [Real.dist_eq,Real.dist_eq,← he _ (hE.1 i hi).1,← he _ (hE.1 i hi).2,sub_sub_sub_cancel_right]

/-- A closed countable exceptional set can include all reference zeros.
No differentiability is assumed at a zero of the periodic ratio. -/
theorem energy_ratio_positive {a b V : ℝ} (hab : a ≤ b) (hV : 0 < V)
    {r g : ℝ → ℝ} (hr : ContinuousOn r (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ r x)
    (hpos : ∃ x ∈ Icc a b, 0 < r x)
    (hg : IntervalIntegrable g volume a b)
    {S : Set ℝ} (hc : IsClosed S) (hs : S.Countable)
    (hd : ∀ x ∈ Ioo a b, x ∉ S → 0 < r x →
      HasDerivAt (energyTraceDeficit V r) (g x) x) :
    (∀ x ∈ Icc a b, 0 < r x) ∧
    AbsolutelyContinuousOnInterval (energyTraceDeficit V r) a b ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      energyTraceDeficit V r y - energyTraceDeficit V r x = ∫ t in x..y, g t := by
  let u := energyTraceDeficit V r
  let A (x : ℝ) := ∫ t in a..x, g t
  let P (x : ℝ) := r x * Real.exp (V * A x)
  have hA : ContinuousOn A (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hP : ContinuousOn P (Icc a b) := hr.mul ((continuousOn_const (c:=V)).mul hA).rexp
  have hI {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      IntervalIntegrable g volume x y := by
    rw [← uIcc_of_le hab] at hx hy
    exact hg.mono_set (uIcc_subset_uIcc hx hy)
  have hA' {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      A y - A x = ∫ t in x..y, g t := by
    unfold A
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI (left_mem_Icc.mpr hab) hx)
        (hI hx hy),add_sub_cancel_left]
  have hlog (x : ℝ) (hx : 0 < r x) : Real.log (P x) = V * (A x - u x) := by
    unfold P u energyTraceDeficit
    rw [Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp]
    field_simp
    ring
  have hq (x : ℝ) (hx : x ∈ Ioo a b) (hxs : x ∉ S) (hxr : 0 < r x) :
      ∃ q : ℚ, P q = P x := by
    have hx' : ContinuousAt r x := hr.continuousAt (mem_of_superset
      (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)
    have hgood : {z | z ∈ Ioo a b ∧ z ∉ S ∧ 0 < r z} ∈ 𝓝 x :=
      inter_mem (Ioo_mem_nhds hx.1 hx.2)
        (inter_mem (hc.isOpen_compl.mem_nhds hxs) (hx'.eventually (lt_mem_nhds hxr)))
    obtain ⟨l,c,⟨hl,hc'⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hgood
    obtain ⟨q,hxq,hqc⟩ := exists_rat_btwn hc'
    have h (z : ℝ) (hz : z ∈ Icc x q) : z ∈ Ioo a b ∧ z ∉ S ∧ 0 < r z :=
      hsub ⟨hl.trans_le hz.1,lt_of_le_of_lt hz.2 hqc⟩
    have hq' := h q (right_mem_Icc.mpr hxq.le)
    have ht : Icc x (q:ℝ) ⊆ Icc a b := fun z hz => Ioo_subset_Icc_self (h z hz).1
    have hu : ContinuousOn u (Icc x q) :=
      continuousOn_const.mul ((hr.mono ht).log (fun z hz => (h z hz).2.2.ne'))
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxq.le hu
      (fun z hz => hd z (h z (Ioo_subset_Icc_self hz)).1
        (h z (Ioo_subset_Icc_self hz)).2.1 (h z (Ioo_subset_Icc_self hz)).2.2)
      (hI (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hq'.1))
    have hdif : A q - A x = u q - u x :=
      (hA' (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hq'.1)).trans H
    refine ⟨q,Real.log_injOn_pos (mul_pos hq'.2.2 (Real.exp_pos _))
      (mul_pos hxr (Real.exp_pos _)) ?_⟩
    rw [hlog q hq'.2.2,hlog x hxr]
    exact congrArg (V * ·) (by linarith : A q - u q = A x - u x)
  have hcount : (P '' Icc a b).Countable := by
    refine ((((hs.image P).union (countable_range (fun q : ℚ => P q))).insert 0).insert
      (P a) |>.insert (P b)).mono ?_
    rintro _ ⟨x,hx,rfl⟩
    rcases hx.2.eq_or_lt with rfl|hxb
    · exact mem_insert _ _
    right
    rcases hx.1.eq_or_lt with rfl|hax
    · exact mem_insert _ _
    right
    rcases (hn x hx).eq_or_lt with hz|hp
    · left
      simp [P,← hz]
    right
    by_cases hxs : x ∈ S
    · exact Or.inl ⟨x,hxs,rfl⟩
    · exact Or.inr (hq x ⟨hax,hxb⟩ hxs hp)
  obtain ⟨z,hz,hzr⟩ := hpos
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < r x := by
    have h : 0 < P x := (energy_const_image hP hcount hz hx) ▸
      (show 0 < P z from mul_pos hzr (Real.exp_pos _))
    exact pos_of_mul_pos_left h (Real.exp_pos _).le
  have hu : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, u y - u x = ∫ t in x..y, g t := by
    intro x hx y hy
    have h := congrArg Real.log (energy_const_image hP hcount hx hy)
    rw [hlog x (hp x hx),hlog y (hp y hy)] at h
    have h' := mul_left_cancel₀ hV.ne' h
    rw [← hA' hx hy]
    linarith
  exact ⟨hp,energy_ac_of_increments hab hg hu,hu⟩

/-- With the trace comparison and the physical derivative, the exact
closed-interval integral has the sign of the endpoint increment. -/
theorem energy_ratio_endpoint {a b V : ℝ} (hab : a ≤ b) (hV : 0 < V)
    {r κ e : ℝ → ℝ} (hr : ContinuousOn r (Icc a b))
    (hn : ∀ x ∈ Icc a b, 0 ≤ r x ∧ r x ≤ 1) (hpos : ∃ x ∈ Icc a b, 0 < r x)
    (hg : IntegrableOn (fun t => 4 * κ t * e t) (Icc a b))
    {S : Set ℝ} (hc : IsClosed S) (hs : S.Countable)
    (hd : ∀ x ∈ Ioo a b, x ∉ S → 0 < r x →
      HasDerivAt (energyTraceDeficit V r) (4 * κ x * e x) x) :
    (∀ x ∈ Icc a b, 0 < r x ∧ 0 ≤ energyTraceDeficit V r x) ∧
    AbsolutelyContinuousOnInterval (energyTraceDeficit V r) a b ∧
    energyTraceDeficit V r b - energyTraceDeficit V r a =
      ∫ t in Icc a b, 4 * κ t * e t := by
  obtain ⟨hp,hu,ht⟩ := energy_ratio_positive hab hV hr (fun x hx => (hn x hx).1) hpos
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg) hc hs hd
  refine ⟨fun x hx => ⟨hp x hx,?_⟩,hu,?_⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hV.le))
      (Real.log_nonpos (hn x hx).1 (hn x hx).2)
  · rw [ht a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab),
      intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]

/-- No exceptional parameters are needed for a derivative on the positive set. -/
theorem energy_ratio_integral {a b V : ℝ} (hab : a ≤ b) (hV : 0 < V)
    {r g : ℝ → ℝ} (hr : ContinuousOn r (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ r x)
    (hpos : ∃ x ∈ Icc a b, 0 < r x) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ x ∈ Ioo a b, 0 < r x → HasDerivAt (energyTraceDeficit V r) (g x) x) :
    (∀ x ∈ Icc a b, 0 < r x) ∧
    AbsolutelyContinuousOnInterval (energyTraceDeficit V r) a b ∧
    energyTraceDeficit V r b - energyTraceDeficit V r a = ∫ t in a..b, g t := by
  obtain ⟨hp,hu,ht⟩ := energy_ratio_positive hab hV hr hn hpos hg isClosed_empty countable_empty
    (fun x hx _ => hd x hx)
  exact ⟨hp,hu,ht a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)⟩

end
end Paper
