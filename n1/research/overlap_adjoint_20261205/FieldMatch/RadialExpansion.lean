import InteriorExpansion
import RadialMeans

/-!
# The cut expansion tested on diagonal positive-time averages

The upper directions can depend on each external smooth vector.
There is no prescribed path, joint uniformity or boundary field input.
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


def radial_expansion (T₀ : SpinMultiplet C₀ B₀ R₀)
    (M : PairFields C₀ φ one S D₁) (eq : q.physical = Z₀.fields.susy)
    (h : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H) (T W J : Type) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] (D : SphereModes A)
    (K : Momentum → ArcGradient C₀ φ M.embed E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H)
    (z : Z) (hz : det z (perp z) = 1) (w : Momentum)
    (X Y₁ : E) : Prop :=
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
    (∀ e, 0 < e → ∀ t, 0 ≤ t →
      radial_diagonal J₀.resolution.smooth w (radialM C₀ R₀ φ z w e t) (cut w e (B₁.field t))) ∧
    (∀ y, L.parity y = y → SingleParity F₀ false (M.embed y)) ∧
    (∀ᶠ e : ℝ in lo, ∀ _ : e ∈ Ioc (0:ℝ) 1,
      (∀ y, cut w e ((K w).i y) = C₀.full (M.embed y) e) ∧
      (∀ t, 0 ≤ t →
        radial_diagonal J₀.resolution.smooth w (radialN C₀ φ z w e t)
          (cut w e (((K w).ray z).field t))))

omit [CompleteSpace E] in
theorem radial_interior (M₀ : SpinMultiplet C₀ B₀ R₀)
    (eq : q.physical = Z₀.fields.susy)
    (loc : (resolved Ψ).Local g q.positive hookTests)
    (tensor : M₀.tensorFields) (charge : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ) {encode : Hook.S → τ}
    (split : splitTests C₀ encode)
    (fields : GradedLabels M₀ Ψ q encode)
    {U : SL2 → H ≃ₗᵢ[ℂ] H} (p : Probe L₀) {X Y₁ : E}
    (data : radial_expansion (Ψ := Ψ) (q := q) M₀ M eq scalar k hn U T W J D K fp cut
      p.spinor (companion p) p.w X Y₁) :
    let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
    let h := fields.probe_fields eq split tensor scalar hn v (companion p) p.w
    let x := compactSite (q := q) (F := resolved Ψ) (same_rotations eq (rotations M₀ tensor)) h
    interior_expansion (Ψ := Ψ) (q := q) M₀ M eq scalar k hn U T W J D K fp cut
      p.spinor (companion p) p.w x X Y₁ := by
  intro v actual x
  have hx : siteComponents (resolved Ψ) (fields.probes φ one v p.spinor p.w) v x :=
    compact_components (F := resolved Ψ) (q := q) (same_rotations eq (rotations M₀ tensor)) actual
  have pair (e : ℝ) (he : 0 < e) (t : ℝ) :=
    radial_products (P₀ := Ψ) (p := 𝓝[{u : Momentum | 0 < u 0}] p.w) (u := id)
      q eq loc M₀ tensor charge cap scalar k hn invar split fields rfl (companion p) hx
      p.unit p.spatial e he t nhdsWithin_le_nhds self_mem_nhdsWithin
  obtain ⟨R,A',φ',L,shell,d,a,second,B₁,mx,my,raw,ord,modes,cost,pt,b,even,tail⟩ := data
  refine ⟨R,A',φ',L,shell,d,a,second,B₁,mx,my,raw,ord,modes,cost,pt,?_,even,?_⟩
  · exact fun e he t ht => radial_identify s (b e he t ht) (pair e he t).2
  filter_upwards [tail] with e he
  intro h₀
  exact ⟨(he h₀).1, fun t ht => radial_identify s ((he h₀).2 t ht) (pair e h₀.1 t).1⟩

#print axioms XuGap.EnergyUnits.radial_interior

end EnergyUnits
end XuGap
