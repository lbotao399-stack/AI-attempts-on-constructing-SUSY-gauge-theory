import TargetLocalNoise.Active

/-! No old-field assumptions on an open region of zero density. Boundary zeros still have to meet the active conditions. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
open TargetLocalWard Paper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : ℕ+} {ρ : Chart N} {P : Set (Edge N)} {f : GaugeField N → ℂ}
variable {M r s a : ℝ} {T : E →L[ℝ] Frame N}

omit [NormedSpace ℝ E] in
theorem off {Q : E → ℂ} (H : E → ℂ) {z : E} (hz : z ∉ closure (Function.support Q)) :
    (fun x => Q x * H x) =ᶠ[𝓝 z] (fun _ => (0:ℂ)) := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with x hx
  have h : Q x = 0 := by
    by_contra h1
    exact hx (subset_closure (show x ∈ Function.support Q from h1))
  exact mul_eq_zero_of_left h _

theorem guarded (h : LocalLaw ρ P f T r s a) (ht : ‖T‖ ≤ r)
    {A : E → Frame N} {Q : E → ℂ} {B d : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (hq : Density Q B d)
    (z : E) (hz : ‖z‖ ≤ 1)
    (hp : z ∈ closure (Function.support Q) → Active (readField ρ f) T A z M r d) :
    ContDiffAt ℝ 6 (fun x => Q x * readField ρ f (A x)) z ∧
    ∀ k : ℕ, k ≤ 6 →
      ‖iteratedFDeriv ℝ k (fun x => Q x * readField ρ f (A x)) z‖ ≤
        3^k * (B * budget (4*M) r s d) := by
  by_cases hx : z ∈ closure (Function.support Q)
  · obtain p := hp hx
    have hu := p.radial _ (right_mem_segment _ _ _)
    have hf : Outer (readField ρ f) (A z) (4*M) :=
      ⟨hu.1,fun k hk => (hu.2 k hk).trans (by linarith)⟩
    refine ⟨(hq z hz).1.mul (hu.1.comp z p.inner.1), fun _ hk => ?_⟩
    exact density_at hz hf p.inner hd h.radius h.small hq hb
      (fun _ hj => active h hz ht p hj) hk
  · have e := off (fun x => readField ρ f (A x)) hx
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e,fun k _ => ?_⟩
    have hn := positive_budget (s:=s) (by positivity : 0 ≤ 4*M) h.radius hd
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    positivity

end
end TargetLocalNoise

#print axioms TargetLocalNoise.off
#print axioms TargetLocalNoise.guarded
