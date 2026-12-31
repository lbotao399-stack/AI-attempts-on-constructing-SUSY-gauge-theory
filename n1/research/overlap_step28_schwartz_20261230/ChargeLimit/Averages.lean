import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity

/-! A strongly continuous unitary group on an invariant differentiable
domain. Its time integrals will be used only in the Hilbert space. -/
noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace ChargeLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

structure Flow (D : Submodule ℂ H) where
  U : ℝ → H ≃ₗᵢ[ℂ] H
  zero : ∀ u, U 0 u = u
  add : ∀ t s u, U (t+s) u = U t (U s u)
  cont : ∀ u, Continuous (fun t => U t u)
  stable : ∀ t (u : D), U t u ∈ D
  diff : ∀ u : D, DifferentiableAt ℝ (fun t => U t u) 0

namespace Flow
variable (F : Flow D)

def act (t : ℝ) (u : D) : D := ⟨F.U t u,F.stable _ _⟩
@[simp] lemma act_val (t : ℝ) (u : D) : (F.act t u:H) = F.U t u := rfl

def Commutes (Q : D →ₗ[ℂ] H) : Prop := ∀ t u, Q (F.act t u) = F.U t (Q u)

def velocity : D →ₗ[ℂ] H where
  toFun u := deriv (fun t => F.U t u) 0
  map_add' u v := by
    simp only [Submodule.coe_add,map_add]
    exact ((F.diff u).hasDerivAt.add (F.diff v).hasDerivAt).deriv
  map_smul' z u := by
    simp only [Submodule.coe_smul,map_smul,RingHom.id_apply]
    exact ((F.diff u).hasDerivAt.const_smul z).deriv

lemma derivative (t : ℝ) (u : D) :
    HasDerivAt (fun s => F.U s u) (F.U t (F.velocity u)) t := by
  have h : HasDerivAt (fun s => F.U s u) (F.velocity u) 0 := (F.diff u).hasDerivAt
  let L := (F.U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have ht := L.continuous.continuousAt.tendsto.comp h.tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply ht.congr'
  apply Eventually.of_forall
  intro s
  simp only [Function.comp_apply,map_smul,map_sub,zero_add,F.zero,F.add]
  rfl

lemma velocity_act (t : ℝ) (u : D) : F.velocity (F.act t u) = F.U t (F.velocity u) := by
  have he : HasDerivAt (fun s => F.U s (F.act t u)) (F.U t (F.velocity u)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (F.derivative t u).tendsto_slope_zero.congr'
    refine Eventually.of_forall fun s => ?_
    simp only [zero_add,F.zero,act_val,← F.add,add_comm t s]
  exact he.deriv

def avg (t : ℝ) (x : H) := ∫ s in (0:ℝ)..t, F.U s x

lemma avg_bound (t : ℝ) (x : H) : ‖F.avg t x‖ ≤ |t| * ‖x‖ := by
  have hu (s : ℝ) (_ : s ∈ Set.uIoc 0 t) : ‖F.U s x‖ ≤ ‖x‖ := (F.U s).norm_map x |>.le
  simpa [avg,mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hu


def avgL (t : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := F.avg t
       map_add' := by
         intro x y
         simp only [avg,map_add]
         exact intervalIntegral.integral_add ((F.cont x).intervalIntegrable _ _)
           ((F.cont y).intervalIntegrable _ _)
       map_smul' := by
         intro z x
         simp only [avg,map_smul,RingHom.id_apply,intervalIntegral.integral_smul]
    } : H →ₗ[ℂ] H) |t| (F.avg_bound t)

@[simp] lemma avgL_apply (t : ℝ) (x : H) : F.avgL t x = F.avg t x := rfl

variable [CompleteSpace H]

lemma avg_velocity (t : ℝ) (u : D) :
    F.avg t (F.velocity u) = F.U t u - (u:H) := by
  simpa only [F.zero,avg] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
      (f:=fun s => F.U s u) (f':=fun s => F.U s (F.velocity u))
      (fun s _ => F.derivative s u) ((F.cont _).intervalIntegrable 0 t))

lemma avg_limit (x : H) :
    Tendsto (fun t : ℝ => t⁻¹ • F.avg t x) (𝓝[≠] 0) (𝓝 x) := by
  have hh := intervalIntegral.integral_hasDerivAt_right ((F.cont x).intervalIntegrable 0 0)
    ((F.cont x).stronglyMeasurableAtFilter _ _) (F.cont x).continuousAt
  simpa [avg,F.zero] using hh.tendsto_slope_zero

/-- An integral of a continuous curve lying in a closed subspace is
obtained by integrating the curve *in that subspace*. -/
lemma subspace_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (M : Submodule ℂ E) (f : ℝ → E) (hf : Continuous f)
    (h : ∀ s, f s ∈ M) (t : ℝ) :
    (∫ s in (0:ℝ)..t, f s) ∈ M.topologicalClosure := by
  let K := M.topologicalClosure
  letI : IsClosed (K : Set E) := M.isClosed_topologicalClosure
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  let g : ℝ → K := fun s => ⟨f s,M.le_topologicalClosure (h s)⟩
  have hg : Continuous g := hf.subtype_mk _
  have he := K.subtypeL.intervalIntegral_comp_comm (μ:=volume) (hg.intervalIntegrable 0 t)
  change (∫ s in (0:ℝ)..t, K.subtypeL (g s)) ∈ K
  rw [he]
  exact Subtype.property _

end Flow
end ChargeLimit
