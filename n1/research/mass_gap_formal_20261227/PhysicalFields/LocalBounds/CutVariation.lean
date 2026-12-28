import LocalBounds.WeightSpace
import LocalBounds.OddAction
/-! A tested variation on a fixed pair of finite-energy vectors. No
assumption on a compressed charge commutator is needed. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul




variable {α : Type} {n : Spatial} {j : ℝ} {T : SL2 → H ≃ₗᵢ[ℂ] H}

variable {Q : Ops D} {u v' : D} {a b : V} {p : Bool}

def Compose.keepsCut (s : Sector D) (Q : Ops D) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ u : D, s.P e u = (u:H) → s.P e (Q.act u) = (Q.act u:H)

theorem Compose.fixed_test (he : 0 < e) (G : D1.RealSmears M q.cut he.le) (a : V)
    {u v : D} (hu : s.P e u = (u:H)) (hv : s.P e v = (v:H)) :
    Tendsto (fun k => ⟪u,D1.tested M (G.test k) a v⟫_ℂ)
      atTop (𝓝 ⟪(u:H),G.read a v⟫_ℂ) := by
  have h := G.moll.point (G.trans.differentiable (G.read a)).continuous (G.trans.bound (G.read a))
  rw [G.trans.origin] at h
  refine ((((innerSL ℂ (u:H)).comp (ContinuousLinearMap.apply ℂ H (v:H))).continuous.tendsto
    _).comp h).congr' (Eventually.of_forall fun i => ?_)
  change ⟪(u:H),G.moll.test _ i v⟫_ℂ = _
  rw [G.form,show q.cut.core he.le u = u from Subtype.ext hu,
    show q.cut.core he.le v = v from Subtype.ext hv]

omit [CompleteSpace H] in
theorem Compose.graded_matrix (Q : Ops D) (p : Bool) (A : Module.End ℂ D) (u v : D) :
    ⟪u,rotatedAction Q.act p A v⟫_ℂ =
      descentPhase * (⟪Q.dagger.act u,A v⟫_ℂ - Continuum.sign p * ⟪u,A (Q.act v)⟫_ℂ) := by
  have hh := Q.dagger.pair u (A v)
  rw [Ops.involution] at hh
  cases p <;> simp [rotatedAction,gradedAction_even,gradedAction_odd,
    Module.End.mul_apply,inner_add_right,inner_sub_right,inner_smul_right,Continuum.sign,hh,mul_add]

theorem Compose.cut_variation (he : 0 < e) (G : D1.RealSmears M q.cut he.le)
    (hQ : keepsCut s Q) (hR : keepsCut s Q.dagger)
    (action : ∀ f, D1.tested M f b = rotatedAction Q.act p (D1.tested M f a))
    {u v : D} (hu : s.P e u = (u:H)) (hv : s.P e v = (v:H)) :
    ⟪(u:H),G.read b v⟫_ℂ = descentPhase *
      (⟪(Q.dagger.act u:H),G.read a v⟫_ℂ -
        Continuum.sign p * ⟪(u:H),G.read a (Q.act v)⟫_ℂ) := by
  have m₁ := fixed_test he G a (hR e he u hu) hv
  have m₂ := fixed_test he G a hu (hQ e he v hv)
  refine tendsto_nhds_unique (fixed_test he G b hu hv)
    (((m₁.sub (m₂.const_mul (Continuum.sign p))).const_mul descentPhase).congr' ?_)
  filter_upwards with k
  simp only [action,graded_matrix]

#print axioms XuGap.Compose.fixed_test
#print axioms XuGap.Compose.graded_matrix
#print axioms XuGap.Compose.cut_variation
end XuGap
