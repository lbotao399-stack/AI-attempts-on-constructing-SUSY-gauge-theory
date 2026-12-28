import FiniteEndpoint

/-!
# Vector tests for the spatial remainder

Use only vector matrix coefficients at the site. The exact radial segment
and the two primitive error estimates recover the band norm conclusion.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000


attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H : Type} {V τ : Type} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {J₀ : JointSpectrum H} {Z₀ : ContinuumSector J₀ G ι}
    {F₀ : PointMultiplet Z₀.fields.susy V τ} {C₀ : MultipletChart Z₀ F₀}
    {φ one : V} {s : Sector J₀.resolution.smooth} {m : Motion s}

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {S : DottedSpin Y Z}

variable {G₁ E₁ F₁ Y₂ I₁ J₁ : Type} [Group G₁] [MeasurableSpace G₁] [MeasurableMul₂ G₁] [MeasurableInv G₁]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℂ F₁]
    [AddCommGroup Y₂] [Module ℂ Y₂] {P₁ : Separated I₁ E₁} {P₂ : Separated J₁ F₁}
    {M₁ : MovingProbes P₁ (atTop : Filter ℝ)} {N₁ : MovingProbes P₂ (atTop : Filter ℝ)}
    {R₁ : NeutralRing G₁ E₁ F₁ Y₂} {m₁ : E₁ →ₗ[ℂ] ℂ} {ξ ξP : ℂ}
    {D₁ : PeriodicComparison R₁ M₁ N₁ m₁ ξ ξP}
    {g : Generators m} {Ψ : PointFamily m Λ} {q : Charges g Ψ.grade}

local notation "lo" => 𝓝[>] (0:ℝ)
variable {A E T W J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {B₀ : SpinKinematics Z₀.action} {R₀ : SpinSlots 1 5 →ₗ[ℂ] V}
    {D : SphereModes A} {M : PairFields C₀ φ one S D₁}
    {fp : FinitePart} {K : Momentum → ArcGradient C₀ φ M.embed E}
    {cut : Momentum → ℝ → E →L[ℂ] Op H}
    {L₀ : Finset UniformGradient.Chart} {v : ℂ} {ℓ : Fin 4 → Λ}


def matrix_expansion (T₀ : SpinMultiplet C₀ B₀ R₀)
    (M : PairFields C₀ φ one S D₁) (eq : q.physical = Z₀.fields.susy)
    (h : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H) (T W J : Type) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] (D : SphereModes A)
    (K : Momentum → ArcGradient C₀ φ M.embed E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H)
    (z : Z) (hz : det z (perp z) = 1) (w : Momentum)
    (x : ℕ → ℝ → physicalSite q z w) (X Y₁ : E) : Prop :=
  ∃ (R : RotationFields Y) (A' : RotationTests T) (φ' : T →ₗ[ℂ] Y →ₗ[ℂ] W)
    (L : PointBoost R.q) (shell : RotationShell R A' φ' J)
    (d : DottedFrame S z R.q) (a : PhysicalFrame M d L shell)
    (second : ArcWilson C₀ M.embed false (second_integral C₀ R₀ φ z))
    (B₁ : WilsonWord E),
    let r := (M.data h k hn).reference fp
    let G := active_gradient D M h k hn K fp w
    let C := (PhysicalFrame.derive (Ψ := Ψ) q a eq h k hn fp hz).collision G
    let U := arc_motion (P := Ψ) T₀ q (K w).first second D M.separates a.charges eq h hz
    let G' := U.read a.charges
    X = collisionEven C G' B₁ ∧ Y₁ = collisionHigh G d ∧
    (∀ n, d.act (S.component n r.v) ≠ 0 →
      tensorCut spin (resolved Ψ) n (fun e => cut w e ((K w).i (d.act (S.component n r.v))))) ∧
    ordered_error a.U ∧ finite_modes D a.U ∧
    (∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ e, 0 < e → ‖cut w e‖ ≤ c * (1+e)^n) ∧
    pointExpansion spin (resolved Ψ) (rayAxis z) 2
      (fun e => cut w e ((K w).i C.primitive + (K w).i (G'.primitive fp w))) ∧
    (∀ e, 0 < e → ∀ t, 0 ≤ t → cut w e (B₁.field t) = inwardM x e t) ∧
    (∀ y, L.parity y = y → SingleParity F₀ false (M.embed y)) ∧
    (∀ᶠ e : ℝ in lo, ∀ _ : e ∈ Ioc (0:ℝ) 1,
      (∀ y, cut w e ((K w).i y) = C₀.full (M.embed y) e) ∧
      matrix_error a.U w e (inwardU x e) ∧
      (∀ t, 0 ≤ t → cut w e (((K w).ray z).field t) = inwardN x e t))

theorem matrix_expansion_read (T₀ : SpinMultiplet C₀ B₀ R₀)
    (eq : q.physical = Z₀.fields.susy)
    (h : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H) (loc : (resolved Ψ).Local g q.positive hookTests)
    (p : Probe L₀) {x : ℕ → ℝ → physicalSite q p.spinor p.w}
    (hx : siteComponents (resolved Ψ) ℓ v x) {X Y₁ : E}
    (data : matrix_expansion (Ψ := Ψ) (q := q) T₀ M eq h k hn spin T W J D K fp cut
      p.spinor (companion p) p.w x X Y₁) :
    arc_expansion (Ψ := Ψ) (q := q) T₀ M eq h k hn spin T W J D K fp cut
      p.spinor (companion p) p.w x X Y₁ := by
  obtain ⟨R,A',φ',L,shell,d,a,second,B₁,r₁,r₂,raw,ord,modes,cost,pt,b,even,tail⟩ := data
  refine ⟨R,A',φ',L,shell,d,a,second,B₁,r₁,r₂,raw,ord,modes,cost,pt,b,even,?_⟩
  filter_upwards [tail] with e he
  intro h₀
  obtain ⟨read,err,n⟩ := he h₀
  refine ⟨read,norm_spatial_error a.U (spatial_recovery a.U ?_ err),n⟩
  exact finite_endpoint ((K p.w).ray p.spinor) B₁ (cut p.w e)
    (bareP g h₀.1.le p.spinor) (bareQ q h₀.1.le p.spinor) n (b e h₀.1)
    (segment_integral loc p.spatial p.unit hx h₀)

#print axioms XuGap.EnergyUnits.matrix_expansion_read
end EnergyUnits
end XuGap
