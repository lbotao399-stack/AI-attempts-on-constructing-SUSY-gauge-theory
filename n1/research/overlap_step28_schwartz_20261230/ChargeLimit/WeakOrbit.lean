import ChargeLimit.OrbitContinuity
import ChargeLimit.FieldDrift

/-! An invariant dense set of test bras suffices. Translate the
weak derivative to every point, integrate there, and use the strong
fundamental theorem only on the continuous orbit of the candidate. -/
noncomputable section
open Paper MeasureTheory Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {μ : Fin 4} {v w : T.H} (V : Kinematics T)

def WeakOrbit (T : QuantumTheory) (μ : Fin 4) (v w : T.H) : Prop :=
  ∀ u : T.domain, HasDerivAt (fun s => ⟪(u:T.H),orbit T μ v s⟫_ℂ) ⟪(u:T.H),w⟫_ℂ 0

include V in
lemma orbit_transfer (r s : ℝ) (u : T.domain) (v : T.H) :
    ⟪(act V (-(s • EuclideanSpace.single μ 1)) 1 u:T.H),orbit T μ v (r-s)⟫_ℂ =
      ⟪(u:T.H),orbit T μ v r⟫_ℂ := by
  have he := V.poincare_mul (s • EuclideanSpace.single μ 1)
    ((r-s) • EuclideanSpace.single μ 1) 1 1
  rw [lorentz_one,one_mulVec,WithLp.toLp_ofLp,one_mul,← add_smul,add_sub_cancel] at he
  let x := s • EuclideanSpace.single μ (1:ℝ)
  have hv : T.poincare x 1 (orbit T μ v (r-s)) = orbit T μ v r :=
    congrArg (fun L : T.H ≃ₗᵢ[ℂ] T.H => L v) he.symm
  rw [← (T.poincare x 1).inner_map_map,hv,← act_val V x,shift_undo]

include V in
lemma orbit_derivative_at (h : WeakOrbit T μ v w) (u : T.domain) (s : ℝ) :
    HasDerivAt (fun r => ⟪(u:T.H),orbit T μ v r⟫_ℂ) ⟪(u:T.H),orbit T μ w s⟫_ℂ s := by
  have hd := (h (act V (-(s • EuclideanSpace.single μ 1)) 1 u)).scomp_of_eq s
    ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
  have he := orbit_transfer (μ:=μ) V s s u w
  rw [sub_self,orbit_at_zero V] at he
  simpa only [Function.comp_def,orbit_transfer V,one_smul,he] using hd

include V in
theorem weak_to_strong (hd : Dense (T.domain : Set T.H)) (hc : OrbitContinuous T w)
    (h : WeakOrbit T μ v w) : HasDerivAt (orbit T μ v) w 0 := by
  have hw : Continuous (orbit T μ w) :=
    Continuous.comp hc ((continuous_id.smul continuous_const).prodMk continuous_const)
  have he (s : ℝ) : orbit T μ v s =
      (∫ r in (0:ℝ)..s, orbit T μ w r) + v := by
    rw [← sub_eq_iff_eq_add]
    apply hd.eq_of_inner_right ℂ
    intro u hu
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun r => ⟪u,orbit T μ v r⟫_ℂ) (f':=fun r => ⟪u,orbit T μ w r⟫_ℂ)
      (fun r _ => orbit_derivative_at V h ⟨u,hu⟩ r)
      ((continuous_const.inner (𝕜:=ℂ) hw).intervalIntegrable 0 s)
    rw [orbit_at_zero V] at hi
    rw [inner_sub_right,← hi]
    exact ((innerSL ℂ u).intervalIntegral_comp_comm (μ:=volume) (hw.intervalIntegrable 0 s))
  have hs := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 0)
    (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  rw [funext he]
  simpa only [orbit_at_zero V] using hs.add_const v

end ChargeLimit.Physical
