import TargetProductReadings.Responses
import TargetProductReadings.Growth

/-! Closure of the frequency estimates and exact integrals under subtraction. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

variable {a b : TestSpace (Sites k)}

theorem observed_sub (n : ℕ) (ξ : Frequency k) :
    observed R c l (a-b) n ξ = observed R c l a n ξ - observed R c l b n ξ := by
  unfold observed response latticeCorrelation
  simp only [sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]

theorem answer_sub {o : Ops V} (E : Euclidean o G)
    (ha : TimeOrdered a) (hb : TimeOrdered b) (ξ : Frequency k) :
    answer G j l (a-b) ξ = answer G j l a ξ - answer G j l b ξ := by
  unfold answer continuum
  rw [← integral_sub (answer_integrable (j := j) E l ha ξ) (answer_integrable E l hb ξ)]
  simp only [sub_apply,sub_mul]

theorem Controlled.sub {o : Ops V} (E : Euclidean o G)
    (ha : Controlled G j c R l a) (hb : Controlled G j c R l b) :
    Controlled G j c R l (a-b) := by
  refine ⟨⟨ha.time.1.sub hb.time.1,(tsupport_sub a b).trans
    (union_subset ha.time.2 hb.time.2)⟩,fun ξ => ?_,?_⟩
  · simp only [observed_sub,answer_sub E ha.time hb.time]
    exact (ha.convergence ξ).sub (hb.convergence ξ)
  obtain ⟨C,p,hC,F⟩ := ha.bound
  obtain ⟨B,q,hB,H⟩ := hb.bound
  have hf : Grows (fun ξ : Frequency k => C * weight p ξ) := ⟨C,p,hC,fun _ => le_rfl⟩
  have hg : Grows (fun ξ : Frequency k => B * weight q ξ) := ⟨B,q,hB,fun _ => le_rfl⟩
  obtain ⟨L,r,hL,H'⟩ := hf.add hg
  refine ⟨L,r,hL,fun n ξ => ?_⟩
  rw [observed_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (F n ξ) (H n ξ)).trans (H' ξ))

theorem zero_controlled : Controlled G j c R l 0 := by
  have h : TimeOrdered (0 : TestSpace (Sites k)) := by
    change HasCompactSupport (fun _ : Sites k => (0:ℂ)) ∧ _
    exact ⟨by simp [HasCompactSupport],support_zero _⟩
  have ho (n) (ξ) : observed R c l 0 n ξ = 0 := by
    simp [observed,response,latticeCorrelation]
  have he (ξ) : answer G j l 0 ξ = 0 := by simp [answer,continuum]
  refine ⟨h,fun ξ => ?_,0,0,le_rfl,fun n ξ => by simp only [ho,norm_zero,zero_mul,le_refl]⟩
  simp only [ho,he]
  exact tendsto_const_nhds

end
end TargetReconstruction.UniformOrder
