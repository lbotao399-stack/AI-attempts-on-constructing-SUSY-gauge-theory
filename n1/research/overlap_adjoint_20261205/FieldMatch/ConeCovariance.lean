import ConePlanes

/-! # Spatial operator estimate from weak first-order covariance -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C₀ : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A₀ : Type} [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀] [FiniteDimensional ℂ A₀]
    {D : SphereModes A₀} {z : Z} {w : Momentum} {d e : ℝ}
    (W : ∀ i, DescendantWord C₀ φ l (components z) i)

set_option maxHeartbeats 400000
open Metric

theorem cap_differentiable (C₀ : MultipletChart Z₀ F) (φ : V) (z : Z) (hd : 0 ≤ d)
    (t : ℝ) {v : Momentum} (hv : v ∈ upper_cap) :
    DifferentiableAt ℝ (cap_product C₀ φ z d t) v := by
  have h : 0 < (ordered_coordinates t v).1 := by
    rw [ordered_components]
    exact mul_pos (Real.exp_pos _) hv.2
  exact (mixed_differential C₀ φ (components (bar z)) hd h).differentiableAt.comp _
    (ordered_coordinates t).differentiableAt

theorem cap_rotated_differentiable {ρ : Fin n → Momentum ≃ₗᵢ[ℝ] Momentum}
    (C₀ : MultipletChart Z₀ F) (φ : V) (z : Z) (hd : 0 ≤ d)
    (h : ∀ i u, ρ i u 0 = u 0) (T : (Fin n → Op H) →L[ℂ] ℂ)
    (t : ℝ) (v : Momentum) (hv : v ∈ upper_cap) :
    DifferentiableAt ℝ (fun x => T (cone_orbit ρ (cap_product C₀ φ z d t) x)) v := by
  have p : DifferentiableAt ℝ (cone_orbit ρ (cap_product C₀ φ z d t)) v := by
    apply differentiableAt_pi.mpr
    intro i
    have e : ρ i v ∈ upper_cap := ⟨((ρ i).norm_map _).trans hv.1,by rw [h]; exact hv.2⟩
    exact (cap_differentiable C₀ φ z hd t e).comp _ (ρ i).toContinuousLinearEquiv.differentiableAt
  exact (T.restrictScalars ℝ).differentiableAt.comp _ p

/-- The action can use a finite family of rotated samples. The
trace is at fixed separation, before subtracting the angular series. -/
def cap_action (a : ℝ → Momentum → Op H) (q : ℝ → ℂ)
    (w : Momentum) (R : Module.Dual ℂ (Op H)) : Prop :=
  ∃ (n : ℕ) (ρ : Fin n → Momentum ≃ₗᵢ[ℝ] Momentum) (k : Fin n)
      (L : Submodule ℂ ((Fin n → Op H) →L[ℂ] ℂ)),
    (∀ i u, ρ i u 0 = u 0) ∧ ρ k w = w ∧
    six_planes (fun t => cone_orbit ρ (a t)) L ∧
    ∃ T ∈ L, T.toLinearMap = R.comp (LinearMap.proj k) ∧
      ∀ u ∈ ball (0:Momentum) 1, 0 < u 0 → ∀ᶠ t in atTop,
        Tendsto (fun s => T (cone_orbit ρ (a t) (cone_direction w s u)))
          (𝓝[>] (0:ℝ)) (𝓝 (q t))

theorem cap_action_jets {q : ℝ → ℂ} {P : Module.Dual ℂ (Op H)}
    (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (hd : 0 ≤ d)
    (h : cap_action (cap_product C₀ φ z d) q w P) :
    orbit_jets (cap_product C₀ φ z d) q w P := by
  obtain ⟨n,ρ,k,L,g,m,act,T,hT,e,r⟩ := h
  apply cone_rotated_jets hw h₀ g m
  refine ⟨T,e,?_⟩
  intro u hu hv
  exact ⟨⟨L,hT,cone_planes_action act
    (fun A _ => cap_rotated_differentiable C₀ φ z hd g A) w u⟩,r u hu hv⟩

def equator_action (C₀ : MultipletChart Z₀ F) (φ : V) (z : Z)
    (w : Momentum) (d : ℝ) (f : ℝ → Op H) : Prop :=
  ∀ x : J.resolution.smooth, ∃ e : ℝ, d ≤ e ∧
    ∃ (T : ℕ → Op H →L[ℂ] ℂ) (B : ℕ → Module.Dual ℂ (Op H)),
      (∀ X, Tendsto (fun i => T i X) atTop (𝓝 ⟪(x:H),X x⟫_ℂ)) ∧
      (∀ X, Tendsto (fun i => B i X) atTop (𝓝 (equator_eval J x d X))) ∧
      ∀ i, cap_action (cap_product C₀ φ z e) (fun t => T i (f t)) w (B i)

theorem action_spatial_error (s : Sector J.resolution.smooth)
    (m : finite_modes D W) (hd : 0 ≤ d) (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    {f : ℝ → Op H} (a : finite_terms f)
    (h : equator_action C₀ φ z w d f) : spatial_error W w d f := by
  apply jets_spatial_error W s m hd hw h₀ a
  intro x
  obtain ⟨e,he,T,B,b,c,u⟩ := h x
  exact ⟨e,he,T,B,b,c,fun i => cap_action_jets hw h₀ (hd.trans he) (u i)⟩

#print axioms XuGap.EnergyUnits.cap_differentiable
#print axioms XuGap.EnergyUnits.cap_rotated_differentiable
#print axioms XuGap.EnergyUnits.cap_action_jets
#print axioms XuGap.EnergyUnits.action_spatial_error

end EnergyUnits
end XuGap
