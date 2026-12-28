import PolarPart
import WeakSegment
import PhysicalExpansion

/-!
# Directional input on the fixed multiplet

The arc estimates are at positive time. Only the spacelike expansion of
the unvaried product is tested on the lower bands. The weighted radial
primitive and the point tensor data are kept separate.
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


def active_gradient (D : SphereModes A) (M : PairFields C₀ φ one S D₁)
    (h : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (K : Momentum → ArcGradient C₀ φ M.embed E) (fp : FinitePart)
    (w : Momentum) : UnitGradient D.expansion S M.tests E :=
  (K w).gradient D M.separates S ((M.data h k hn).reference fp).v w

def arc_expansion (T₀ : SpinMultiplet C₀ B₀ R₀)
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
      spatial_error a.U w e (inwardU x e) ∧
      (∀ t, 0 ≤ t → cut w e (((K w).ray z).field t) = inwardN x e t))

def residual_spin (spin : SL2 → H ≃ₗᵢ[ℂ] H) (fp : FinitePart)
    (cut : ℝ → E →L[ℂ] Op H) (z : Z) {w : Momentum}
    (x : ℕ → ℝ → physicalSite q z w) (X Y₁ : E) : Prop :=
  highComponents spin (resolved Ψ) (fun e => cut e Y₁) ∧
  (∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ e, 0 < e → ‖cut e‖ ≤ c * (1+e)^n) ∧
  ∃ (B₁ : WilsonWord E) (Y₀ : E), X = Y₀ + B₁.integrated fp ∧
    pointExpansion spin (resolved Ψ) (rayAxis z) 2 (fun e => cut e Y₀) ∧
    ∀ e, 0 < e → ∀ t, 0 ≤ t → cut e (B₁.field t) = inwardM x e t

theorem arc_site (T₀ : SpinMultiplet C₀ B₀ R₀)
    (eq : q.physical = Z₀.fields.susy)
    (h : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H) (loc : (resolved Ψ).Local g q.positive hookTests)
    (p : Probe L₀) {x : ℕ → ℝ → physicalSite q p.spinor p.w}
    (hx : siteComponents (resolved Ψ) ℓ v x) {X Y₁ : E}
    (data : arc_expansion (Ψ := Ψ) (q := q) T₀ M eq h k hn spin T W J D K fp cut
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
    filter_upwards [tail] with e he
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
    · exact spatial_part a.U M.separates fp ord modes p.unit h₀.1.le err U.U (fun _ _ => rfl)
  refine ⟨?_,cost,B₁,_,rfl,pt,b⟩
  exact higher_tensor spin p.normalized.1 d G.v
    (fun e => (cut p.w e).toLinearMap.comp (K p.w).i) raw

#print axioms XuGap.EnergyUnits.arc_site
end EnergyUnits
end XuGap
