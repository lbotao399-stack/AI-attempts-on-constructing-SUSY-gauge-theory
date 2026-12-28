import PhysicalMotion
import FrameExpansion

/-!
# Physical collision and the remaining directional Wilson data

One read of all local fields on each small energy band suffices for
both actions. The two radial sources and the oriented Wilson matching
remain external data.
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
    {G ι : Type} [Group G] [TopologicalSpace G]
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
variable {Ω A B E T W J O : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {D₀ : AngularExpansion Ω A B}

def physical_expansion (M : PairFields C₀ φ one S D₁) (eq : q.physical = Z₀.fields.susy)
    (h : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H) (T W J O : Type) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    (K : Momentum → UnitGradient D₀ S M.tests E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H)
    (z : Z) (hz : det z (perp z) = 1) (w : Momentum)
    (x : ℕ → ℝ → physicalSite q z w) (X Y₁ : E) : Prop :=
  ∃ (R : RotationFields Y) (A' : RotationTests T) (φ' : T →ₗ[ℂ] Y →ₗ[ℂ] W)
    (L : PointBoost R.q) (shell : RotationShell R A' φ' J)
    (d : DottedFrame S z R.q) (a : PhysicalFrame M d L shell)
    (D : PhysicalMotion M.separates D₀ (K w).N z)
    (U : WilsonWord O) (B₁ : WilsonWord E) (j : Y →ₗ[ℂ] O)
    (out : ℝ → O →L[ℂ] Op H),
    let ref := (M.data h k hn).reference fp
    let C := (PhysicalFrame.derive (Ψ := Ψ) q a eq h k hn fp hz).collision (K w)
    let G' := D.read a.charges
    X = collisionEven C G' B₁ ∧ Y₁ = collisionHigh (ref.gradient (K w)) d ∧
    (∀ n, d.act (S.component n ref.v) ≠ 0 →
      tensorCut spin (resolved Ψ) n (fun e => cut w e ((K w).i (d.act (S.component n ref.v))))) ∧
    (∀ᶠ t in atTop, (∑ n, U.c n t • U.O n) =
      j ((∑ i, components (bar z) i • (C.U i).localSum () t) + G'.U.localSum (D₀.ev (K w).w) t)) ∧
    (∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ e, 0 < e → ‖cut w e‖ ≤ c * (1+e)^n) ∧
    pointExpansion spin (resolved Ψ) (rayAxis z) 2
      (fun e => cut w e ((K w).i C.primitive + (K w).i (G'.primitive fp (K w).w))) ∧
    (∀ e, 0 < e → ∀ t, 0 ≤ t → cut w e (B₁.field t) = inwardM x e t) ∧
    (∀ v, L.parity v = v → SingleParity F₀ false (M.embed v)) ∧
    (∀ᶠ e : ℝ in lo, ∀ _ : e ∈ Ioc (0:ℝ) 1,
      (∀ y, out e (j y) = C₀.full (M.embed y) e) ∧
      (∀ y, cut w e ((K w).i y) = C₀.full (M.embed y) e) ∧
      (∀ᶠ t in atTop, out e (U.field t) = inwardU x e t) ∧
      (∀ t, 0 ≤ t → cut w e (((K w).ray z).field t) = inwardN x e t))

omit [CompleteSpace E] in
theorem physical_collision (M : PairFields C₀ φ one S D₁) (eq : q.physical = Z₀.fields.susy)
    (h : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    {K : Momentum → UnitGradient D₀ S M.tests E} {fp : FinitePart}
    {cut : Momentum → ℝ → E →L[ℂ] Op H}
    {z : Z} (hz : det z (perp z) = 1) {w : Momentum}
    {x : ℕ → ℝ → physicalSite q z w} {X Y₁ : E}
    (data : physical_expansion (Ψ := Ψ) (q := q) M eq h k hn spin T W J O K fp cut z hz w x X Y₁) :
    frame_expansion (q := q) (F := resolved Ψ) spin T W J O K fp cut
      ((M.data h k hn).reference fp) z w x X Y₁ := by
  obtain ⟨R,A',φ',L,shell,d,a,D,U,B₁,j,out,c₁,c₂,c₃,c₄,c₅,c₆,c₇,even,tail⟩ := data
  let C := (PhysicalFrame.derive (Ψ := Ψ) q a eq h k hn fp hz).collision (K w)
  refine ⟨R,A',φ',components (bar z),L,shell,d,PhysicalFrame.derive (Ψ := Ψ) q a eq h k hn fp hz,
    D.read a.charges,U,B₁,j,out,c₁,c₂,c₃,c₄,c₅,c₆,c₇,?_⟩
  filter_upwards [tail] with e he
  intro h₀
  obtain ⟨read,local_read,u,n⟩ := he h₀
  refine ⟨?_,?_,u,n⟩
  · intro v _
    exact (read _).trans ((a.charges.bare_along (P := Ψ) C₀ q eq h₀.1 v).trans
      (congrArg (bareP g h₀.1.le z) (local_read v).symm))
  intro v hv
  have pv : SingleParity F₀ false (M.embed v) := by
    change v ∈ ({C.primitive,(D.read a.charges).primitive fp (K w).w} : Set Y) at hv
    rcases hv with rfl|hv
    · exact even _ C.weights.1
    rw [Set.mem_singleton_iff] at hv
    rw [hv]
    exact D.primitive_even a.charges fp (K w).w
  exact (read _).trans ((a.charges.bare_q (P := Ψ) C₀ q eq h₀.1.le pv).trans
    (congrArg (bareQ q h₀.1.le z) (local_read v).symm))

#print axioms XuGap.EnergyUnits.physical_collision
end EnergyUnits
end XuGap
