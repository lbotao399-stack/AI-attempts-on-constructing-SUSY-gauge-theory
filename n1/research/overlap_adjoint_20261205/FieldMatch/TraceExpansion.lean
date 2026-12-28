import FixedPair
import EdgeError

/-!
# Deriving the spatial initial identity from the two averaged estimates

The boundary value is evaluated only at the cut of the original smoothed
spatial product. All positive-time samples use the two actual moving
primitives. At the boundary one may either continue the angular error
using the disk, use first-order meridian transport, use weak first-order
covariance on the six planes or use a reflected test on the same
sector. The interior six-plane option uses the spacelike trace proved
for the canonical fields. The reflected alternative allows the fixed
weighted time integral without any rate in the separation.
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


def trace_expansion (T₀ : SpinMultiplet C₀ B₀ R₀)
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
    regular_arcs (K w).first second ∧ finite_modes D a.U ∧
    (∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ e, 0 < e → ‖cut w e‖ ≤ c * (1+e)^n) ∧
    pointExpansion spin (resolved Ψ) (rayAxis z) 2
      (fun e => cut w e ((K w).i C.primitive + (K w).i (G'.primitive fp w))) ∧
    (∀ e, 0 < e → ∀ t, 0 ≤ t → cut w e (B₁.field t) = inwardM x e t) ∧
    (∀ y, L.parity y = y → SingleParity F₀ false (M.embed y)) ∧
    (∀ᶠ e : ℝ in lo, ∀ _ : e ∈ Ioc (0:ℝ) 1,
      (∀ y, cut w e ((K w).i y) = C₀.full (M.embed y) e) ∧
      (spatial_trace a.U w e (inwardU x e) ∨
        equator_transport C₀ φ z w e (inwardU x e) ∨
        equator_action C₀ φ z w e (inwardU x e) ∨
        equator_planes C₀ φ z w e ∨
        reflectedTest J₀ s.Ω (heatPair x) (heatPolar a.U w)) ∧
      (∀ t, 0 ≤ t → cut w e (((K w).ray z).field t) = inwardN x e t))

theorem trace_site (T₀ : SpinMultiplet C₀ B₀ R₀)
    (eq : q.physical = Z₀.fields.susy)
    (h : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H) (loc : (resolved Ψ).Local g q.positive hookTests)
    (p : Probe L₀) {x : ℕ → ℝ → physicalSite q p.spinor p.w}
    (hx : siteComponents (resolved Ψ) ℓ v x) {X Y₁ : E}
    (boundary : edge_trace C₀ φ p.spinor p.w (inwardU x))
    (reflect : ∀ W : ∀ i, DescendantWord C₀ φ M.embed (components p.spinor) i,
      reflectedTest J₀ s.Ω (heatPair x) (heatPolar W p.w) →
      ∀ e : ℝ, 0 < e → spatial_error W p.w e (inwardU x e))
    (data : trace_expansion (Ψ := Ψ) (q := q) T₀ M eq h k hn spin T W J D K fp cut
      p.spinor (companion p) p.w x X Y₁) :
    startIdentity v p x (collisionFamily (active_gradient D M h k hn K fp) fp cut)
      (fun e => cut p.w e X) (fun e => cut p.w e Y₁) ∧
    residual_spin (Ψ := Ψ) spin fp (cut p.w) p.spinor x X Y₁ := by
  obtain ⟨R,A',φ',L,shell,d,a,second,B₁,rfl,rfl,raw,ord,modes,cost,pt,b,even,tail⟩ := data
  let G := active_gradient D M h k hn K fp p.w
  let C := (PhysicalFrame.derive (Ψ := Ψ) q a eq h k hn fp (companion p)).collision G
  let U := arc_motion (P := Ψ) T₀ q (K p.w).first second D M.separates a.charges eq h (companion p)
  let j := fun e => (chartRead C₀ e).comp M.embed
  constructor
  · apply weak_start (K := active_gradient D M h k hn K fp) loc p C (U.read a.charges) B₁ j cut hx
    have bands : ∀ᶠ e : ℝ in lo, finite_terms (inwardU x e) := by
      filter_upwards [tail,Ioc_mem_nhdsGT zero_lt_one] with e he h₀
      exact finite_endpoint ((K p.w).ray p.spinor) B₁ (cut p.w e)
        (bareP g h₀.1.le p.spinor) (bareQ q h₀.1.le p.spinor) (he h₀).2.2 (b e h₀.1)
        (segment_integral loc p.spatial p.unit hx h₀)
    filter_upwards [tail,edge_interval bands,bands] with e he near radial
    intro h₀
    obtain ⟨read,err,n⟩ := he h₀
    refine ⟨?_,?_,?_,n,b e h₀.1⟩
    · intro y _
      exact (a.charges.bare_along (P := Ψ) C₀ q eq h₀.1 y).trans
        (congrArg (bareP g h₀.1.le p.spinor) (read y).symm)
    · intro y hy
      have py : SingleParity F₀ false (M.embed y) := by
        change y ∈ ({C.primitive,(U.read a.charges).primitive fp p.w} : Set Y) at hy
        rcases hy with rfl|hy
        · exact even _ C.weights.1
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact U.primitive_even a.charges fp p.w
      exact (a.charges.bare_q (P := Ψ) C₀ q eq h₀.1.le py).trans
        (congrArg (bareQ q h₀.1.le p.spinor) (read y).symm)
    · have positive := tested_order_from_arcs (P := Ψ) (N := (K p.w).first)
        (M := second) a.U T₀ q eq h (companion p) ord modes
      have spatial : spatial_error a.U p.w e (inwardU x e) :=
        err.elim (trace_spatial_error a.U s p.unit radial) (fun h₁ =>
          h₁.elim (equator_spatial_error a.U s modes h₀.1.le p.unit radial)
            (fun h₂ => h₂.elim (action_spatial_error a.U s modes h₀.1.le p.unit p.spatial radial)
              (fun h₃ => h₃.elim
                (edge_spatial_error a.U s modes h₀.1 p.unit p.spatial boundary near)
                (fun hn => reflect a.U hn e h₀.1))))
      exact tested_spatial_part a.U M.separates fp positive modes p.unit h₀.1.le spatial
        U.U (fun _ _ => rfl)
  refine ⟨?_,cost,B₁,_,rfl,pt,b⟩
  exact higher_tensor spin p.normalized.1 d G.v
    (fun e => (cut p.w e).toLinearMap.comp (K p.w).i) raw

#print axioms XuGap.EnergyUnits.trace_site
end EnergyUnits
end XuGap
