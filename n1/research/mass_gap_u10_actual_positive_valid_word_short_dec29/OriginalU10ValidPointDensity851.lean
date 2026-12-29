import XuGap.OriginalU10ValidSlabJoint851
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
variable {X H:Type} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
 (μ:Measure X) (v:X→H) (w:X→ℝ) (p:H) (ε:ℝ)
 (hw:Integrable w μ) (hvw:Integrable (fun x=>w x • v x) μ)
 (hone:∫ x,w x ∂μ=1) (hnon:∀ᵐ x ∂μ,0≤w x)
 (hclose:∀ᵐ x ∂μ,w x≠0→‖v x-p‖≤ε)
include hw hvw hone hnon hclose in
/-- Original Lemma2(c) point-vector compact profile integral converges
in norm via its actual normalized nonnegative product profile. This
is a bound for the same original smeared word, not a new vector. -/
theorem originalU10NormalizedWordApprox851:
    ‖(∫ x,w x • v x ∂μ)-p‖≤ε:=by
  have hp:Integrable (fun x=>w x • p) μ:=hw.smul_const p
  have hsub:Integrable (fun x=>w x • (v x-p)) μ:=by
    simpa only [smul_sub] using hvw.sub hp
  have hei:(∫ x,w x • (v x-p) ∂μ)=(∫ x,w x • v x ∂μ)-p:=by
    simp only [smul_sub,integral_sub hvw hp,integral_smul_const,hone,one_smul]
  rw [←hei]
  calc
    _ ≤ ∫ x,‖w x • (v x-p)‖ ∂μ:=norm_integral_le_integral_norm _
    _ ≤ ∫ x,ε*w x ∂μ:=by
      apply integral_mono_ae hsub.norm (hw.const_mul ε)
      filter_upwards [hnon,hclose] with x hx hcx
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx,mul_comm ε]
      by_cases hz:w x=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hcx hz) hx
    _ = ε:=by rw [integral_const_mul,hone,mul_one]

variable {W I:Type} [NormedSpace ℂ H]
 (G:OriginalU10ValidWordChart851 W) (read:OriginalU10ValidIndex851 G→H)
 (point:I→H) (hPoint:Dense (↑(Submodule.span ℂ (Set.range point)):Set H))
 (hApprox:∀ i: I,∀ ε:ℝ,0<ε→∃ L:OriginalU10ValidIndex851 G,‖point i-read L‖<ε)
include hPoint hApprox in
omit [NormedSpace ℝ H] [CompleteSpace H] in
/-- Original pairwise distinct positive-time point vectors span a dense
subspace by Operators Lemma2(c). The same admitted compact word span
is dense after approximating each point vector by one such word. -/
theorem originalU10AdmittedWordDense851:
    Dense (↑(Submodule.span ℂ (Set.range read)):Set H):=by
  let M:=Submodule.span ℂ (Set.range read)
  have hr:Set.range point⊆(↑M.topologicalClosure:Set H):=by
    rintro _ ⟨i,rfl⟩
    change point i∈closure (↑M:Set H)
    rw [Metric.mem_closure_iff]
    intro e he
    rcases hApprox i e he with ⟨L,hL⟩
    exact ⟨read L,Submodule.subset_span (Set.mem_range_self L),by simpa [dist_eq_norm] using hL⟩
  have hs:Submodule.span ℂ (Set.range point)≤M.topologicalClosure:=Submodule.span_le.mpr hr
  rw [dense_iff_closure_eq]
  change (↑M.topologicalClosure:Set H)=Set.univ
  apply Set.eq_univ_of_univ_subset
  rw [←hPoint.closure_eq]
  exact closure_minimal hs M.isClosed_topologicalClosure
#print axioms originalU10NormalizedWordApprox851
#print axioms originalU10AdmittedWordDense851
end
end XuGap.NativeSchwartz
