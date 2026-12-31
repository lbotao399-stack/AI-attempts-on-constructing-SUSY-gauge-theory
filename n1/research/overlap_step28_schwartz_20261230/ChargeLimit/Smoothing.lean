import ChargeLimit.Averages
import Mathlib.Tactic.Ring

/-! The square-root energy estimate gives a bounded time integral of
an unbounded operator. All estimates are transferred as closed conditions
on the joint graph of the operator and the infinitesimal generator. -/
noncomputable section
open MeasureTheory
open scoped Topology
namespace ChargeLimit.Flow
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {F : Flow D} {Q : D →ₗ[ℂ] H} {C : ℝ}

def EnergyControl (F : Flow D) (Q : D →ₗ[ℂ] H) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ u, ‖Q u‖^2 ≤ C * ‖(u:H)‖ * ‖F.velocity u‖

def joint (F : Flow D) (Q : D →ₗ[ℂ] H) : Submodule ℂ (H × H × H) :=
  LinearMap.range (D.subtype.prod (Q.prod F.velocity))

lemma joint_mem (F : Flow D) (Q : D →ₗ[ℂ] H) (u : D) :
    ((u:H),Q u,F.velocity u) ∈ F.joint Q := ⟨u,rfl⟩

variable [CompleteSpace H]

lemma integral_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g : ℝ → H} {h : ℝ → E} (hg : Continuous g) (hh : Continuous h)
    (t : ℝ) : (∫ s in (0:ℝ)..t, (g s, h s)) =
      ((∫ s in (0:ℝ)..t, g s), ∫ s in (0:ℝ)..t, h s) := by
  have hi : IntervalIntegrable (fun s => (g s,h s)) volume 0 t :=
    (hg.prodMk hh).intervalIntegrable _ _
  exact Prod.ext ((ContinuousLinearMap.fst ℂ H E).intervalIntegral_comp_comm hi).symm
    ((ContinuousLinearMap.snd ℂ H E).intervalIntegral_comp_comm hi).symm

lemma averaged_joint (hQ : F.Commutes Q) (u : D) (t : ℝ) :
    (F.avg t u,F.avg t (Q u),F.U t u - (u:H)) ∈ (F.joint Q).topologicalClosure := by
  have hg (s : ℝ) :
      (F.U s u,F.U s (Q u),F.U s (F.velocity u)) ∈ F.joint Q := by
    simpa only [hQ _,velocity_act,act_val] using F.joint_mem Q (F.act s u)
  have ht := subspace_integral (F.joint Q) _
    ((F.cont (u:H)).prodMk ((F.cont (Q u)).prodMk (F.cont (F.velocity u)))) hg t
  rw [integral_pair (F.cont (u:H)) ((F.cont (Q u)).prodMk (F.cont (F.velocity u))),
    integral_pair (F.cont (Q u)) (F.cont (F.velocity u))] at ht
  rw [← F.avg_velocity]
  exact ht

/-- The estimate uses no invariance of D under Q and does not require
D to be closed under averaging. -/
theorem regularized_bound (hQ : F.Commutes Q) (hc : F.EnergyControl Q C)
    (t : ℝ) (u : D) : ‖F.avg t (Q u)‖ ≤ Real.sqrt (2*C*|t|) * ‖(u:H)‖ := by
  have hC := hc.1
  let S : Set (H × H × H) := {p | ‖p.2.1‖^2 ≤ C * ‖p.1‖ * ‖p.2.2‖}
  have hs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hm : (F.joint Q : Set (H × H × H)) ⊆ S := by
    rintro _ ⟨v,rfl⟩
    exact hc.2 v
  have he : ‖F.avg t (Q u)‖^2 ≤ C * ‖F.avg t u‖ * ‖F.U t u - (u:H)‖ :=
    closure_minimal hm hs (averaged_joint hQ u t)
  have ht : ‖F.U t u - (u:H)‖ ≤ 2 * ‖(u:H)‖ := by
    simpa only [(F.U t).norm_map,two_mul] using norm_sub_le (F.U t u) (u:H)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  refine he.trans ?_
  calc
    _ ≤ C * (|t| * ‖(u:H)‖) * (2 * ‖(u:H)‖) := by
      gcongr
      exact F.avg_bound _ _
    _ = _ := by ring

def extended (hQ : F.Commutes Q) (hc : F.EnergyControl Q C) (t : ℝ) : H →L[ℂ] H :=
  ((((F.avgL t).toLinearMap.comp Q).mkContinuous (Real.sqrt (2*C*|t|))
    (regularized_bound hQ hc t))).extend D.subtypeL

lemma extended_on (hd : Dense (D : Set H)) (hQ : F.Commutes Q) (hc : F.EnergyControl Q C)
    (t : ℝ) (u : D) : extended hQ hc t u = F.avg t (Q u) :=
  ContinuousLinearMap.extend_eq _ hd.denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing _

end ChargeLimit.Flow
