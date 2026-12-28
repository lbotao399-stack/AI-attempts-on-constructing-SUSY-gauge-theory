import TubeReadings

/-! # Angular differentiation closes the finite orbit of all smooth matrix elements -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



open Matrix
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

variable [MeasurableSpace G] {B₀ : SpinKinematics Z₀.action}
    {R₀ : SpinSlots 1 5 →ₗ[ℂ] V} {T : SL2 → H ≃ₗᵢ[ℂ] H} {h : SL2} {g : G}

variable {φ : V} {u : WeylPair} {z : UniformGradient.Z} {v : Momentum} {n : ℕ}
    (A : SpinMultiplet C B₀ R₀)

open Continuum (Sector Motion Generators PointFamily Charges)
variable {s : Sector J.resolution.smooth} {m : Motion s} {g₀ : Generators m}
    {Λ : Type*} {Ψ : PointFamily m Λ} (q : Charges g₀ Ψ.grade)

variable {r : Fin n → SU2}

theorem tube_probe_deriv (eq : q.physical = Z₀.fields.susy)
    (invar : ∀ r, A.act r φ = φ) (spin : spinMatch B₀ T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (span : tubeChannels ≤ Submodule.span ℂ (range (fun i => tubeOrbit (components (bar z)) (r i))))
    {D : (Fin n → Op H) →L[ℂ] ℂ} (hD : D ∈ tubeProbes C φ z d T r)
    {i j : Fin 4} (hij : i < j) :
    tubePlane i j ∈ cone_available (tubeList C φ z d r) D (tubeSpan C φ z d T r) := by
  obtain ⟨x,y,u,hx,hy,h⟩ := hD
  obtain ⟨x',y',l,k,hx',hy',hl,q'⟩ := tube_identity (Ψ := Ψ) A q eq invar spin unit mul strong
    hx hy u hij
  obtain ⟨U,hu,eu⟩ := tube_reach A invar spin strong hx hy span hl
  obtain ⟨P,hp,ep⟩ := tube_reach A invar spin strong hx hy' span (tube_weight_mem u)
  obtain ⟨Q,hq,eq'⟩ := tube_reach A invar spin strong hx' hy span (tube_weight_mem u)
  let L := tubeSpan C φ z d T r
  refine ⟨k • (U+P+Q),L.smul_mem k (L.add_mem (L.add_mem hu hp) hq),
    Eventually.of_forall fun t v hv => ?_⟩
  have he : (fun w => D (tubeList C φ z d r t w)) =ᶠ[𝓝 v]
      tubeSample C φ d x y (tubeWeights u) t := by
    have a : Continuous (fun w : Momentum => w 0) := by fun_prop
    filter_upwards [a.continuousAt.eventually (lt_mem_nhds hv.2)] with w hw
    exact h t w hw
  rw [he.fderiv_eq,q' t v hv.2,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,eu t v hv.2,
    ep t v hv.2,eq' t v hv.2]

theorem tube_six_planes (eq : q.physical = Z₀.fields.susy)
    (invar : ∀ r, A.act r φ = φ) (spin : spinMatch B₀ T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (span : tubeChannels ≤ Submodule.span ℂ (range (fun i => tubeOrbit (components (bar z)) (r i)))) (hd : 0 ≤ d) :
    six_planes (tubeList C φ z d r) (tubeSpan C φ z d T r) := by
  let L := tubeSpan C φ z d T r
  have diff (D : (Fin n → Op H) →L[ℂ] ℂ) (t : ℝ) (v : Momentum) (hv : v ∈ upper_cap) :
      DifferentiableAt ℝ (fun w => D (tubeList C φ z d r t w)) v :=
    cap_rotated_differentiable (ρ := fun i => tubeTurn (r i)) C φ z hd
      (fun i => tube_turn_time (r i)) D t v hv
  intro D hD i j ij
  change D ∈ Submodule.span ℂ (tubeProbes C φ z d T r) at hD
  induction hD using Submodule.span_induction with
  | mem D h =>
    exact tube_probe_deriv (Ψ := Ψ) A q eq invar spin unit mul strong span h ij
  | zero =>
    refine ⟨0,L.zero_mem,Eventually.of_forall fun t v _ => ?_⟩
    simp
  | add U W _ _ hu hw =>
    obtain ⟨P,hp,ep⟩ := hu
    obtain ⟨Q,hq,eq'⟩ := hw
    refine ⟨P+Q,L.add_mem hp hq,?_⟩
    filter_upwards [ep,eq'] with t a b
    intro v hv
    simp only [ContinuousLinearMap.add_apply,fderiv_add (diff U t v hv) (diff W t v hv),
      a v hv,b v hv]
  | smul k U _ hu =>
    obtain ⟨P,hp,ep⟩ := hu
    refine ⟨k • P,L.smul_mem k hp,?_⟩
    filter_upwards [ep] with t a
    intro v hv
    simp only [ContinuousLinearMap.smul_apply,fderiv_const_smul (diff U t v hv),a v hv]

#print axioms XuGap.EnergyUnits.tube_probe_deriv
#print axioms XuGap.EnergyUnits.tube_six_planes

end EnergyUnits
end XuGap
