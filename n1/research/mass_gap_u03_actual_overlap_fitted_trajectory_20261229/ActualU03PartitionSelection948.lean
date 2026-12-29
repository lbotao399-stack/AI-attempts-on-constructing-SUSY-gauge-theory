import Mathlib

/-! Original Proposition 123.1 ordered common target selection.
At zeros the deficit is TOP, never a totalized log 0. Fixed common
depth sequence precedes coupling-dependent period subsequence. -/
noncomputable section
namespace XuGap.ActualU03PartitionSelection948
open MeasureTheory Filter Topology
open scoped ENNReal

def deficit (D V M:ℝ):ℝ≥0∞ := if 0<D then ENNReal.ofReal (M-Real.log D/V) else ⊤

theorem deficit_lower (D V M:ℝ) (hV:0<V) (B:ℕ) (h:deficit D V M<B) :
    Real.exp ((M-B)*V)≤D := by
  have hD:0<D:=by
    by_contra hn
    simp [deficit,hn] at h
  rw [deficit,if_pos hD] at h
  have hB : 0<(B:ℝ≥0∞):=(zero_le _).trans_lt h
  have hb : (0:ℝ)<B := by exact_mod_cast hB
  have e : M-Real.log D/V < (B:ℝ) := by
    by_cases hn:0≤M-Real.log D/V
    · exact (ENNReal.ofReal_lt_coe_iff hn).mp h
    · linarith
  apply (Real.le_log_iff_exp_le hD).mp
  have h' : (M-B)*V≤Real.log D := by
    have ee: (M-B)<Real.log D/V:=by linarith
    exact ((lt_div_iff₀ hV).mp ee).le
  exact h'

theorem common_target {A:Type} [MeasurableSpace A] (μ:Measure A)
    (D:ℕ→A→ℝ) (V:ℕ→ℝ) (M:ℝ) (hV:∀ i,0<V i)
    (hm:∀ i,Measurable (fun t=>deficit (D i t) (V i) M))
    (C:ℝ≥0∞) (hC:C≠∞)
    (hI:∀ i,∫⁻ t,deficit (D i t) (V i) M ∂μ≤C)
    (good:A→Prop) (hg:∀ᵐ t ∂μ,good t) :
    ∀ᵐ t ∂μ,good t ∧ ∃ B:ℕ,∃ k:ℕ→ℕ,StrictMono k ∧
      ∀ j,Real.exp ((M-B)*V (k j))≤D (k j) t := by
  let F:=fun i t=>deficit (D i t) (V i) M
  have hi:∫⁻ t,liminf (fun i=>F i t) atTop ∂μ≤C:=by
    refine (lintegral_liminf_le hm).trans ?_
    rw [liminf_eq_iSup_iInf_of_nat]
    apply iSup_le
    intro n
    exact (iInf_le_of_le n (iInf_le_of_le le_rfl (hI n)))
  have hfin:∀ᵐ t ∂μ,liminf (fun i=>F i t) atTop<∞:=
    ae_lt_top (Measurable.liminf hm) (ne_top_of_le_ne_top hC hi)
  filter_upwards [hfin,hg] with t ht hgt
  obtain ⟨B,hB⟩:=ENNReal.exists_nat_gt ht.ne
  obtain ⟨k,hk,hkB⟩:=extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h:=hB))
  exact ⟨hgt,B,k,hk,fun j=>deficit_lower _ _ _ (hV _) B (hkB j)⟩

theorem eventual_depth_lower {A:Type} (D:ℕ→A→ℝ) (Dfinite:ℕ→ℕ→A→ℝ)
    (depth:ℕ→ℕ) (t:A) (V:ℕ→ℝ) (M:ℝ) (B:ℕ) (k:ℕ→ℕ)
    (hlim:∀ i,Tendsto (fun n=>Dfinite i (depth n) t) atTop (𝓝 (D i t)))
    (h:∀ j,Real.exp ((M-B)*V (k j))≤D (k j) t) :
    ∀ j,∀ᶠ n in atTop,Real.exp ((M-B)*V (k j))/2≤Dfinite (k j) (depth n) t := by
  intro j
  let x:=Real.exp ((M-B)*V (k j))
  have hx:0<x:=Real.exp_pos _
  have hh:x/2<D (k j) t:=by linarith [h j]
  exact (hlim (k j)).eventually (eventually_ge_nhds hh)

end XuGap.ActualU03PartitionSelection948
end
#print axioms XuGap.ActualU03PartitionSelection948.deficit_lower
#print axioms XuGap.ActualU03PartitionSelection948.common_target
#print axioms XuGap.ActualU03PartitionSelection948.eventual_depth_lower
