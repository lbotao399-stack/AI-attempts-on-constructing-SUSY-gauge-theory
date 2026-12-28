import TraceExpansion

/-!
# Using the same coefficients in the strict and non-strict energy estimates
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
    {B₀ : SpinKinematics Z₀.action} {R₀ : SpinSlots 1 5 →ₗ[ℂ] V}
    {φ one : V} {s : Sector J₀.resolution.smooth} {m : Motion s}

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {S : DottedSpin Y Z}

variable {G₁ E₁ F₁ Y₂ I₁ J₁ : Type} [Group G₁] [MeasurableSpace G₁] [MeasurableMul₂ G₁] [MeasurableInv G₁]
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℂ F₁]
    [AddCommGroup Y₂] [Module ℂ Y₂] {P₁ : Separated I₁ E₁} {P₂ : Separated J₁ F₁}
    {M₁ : MovingProbes P₁ (atTop : Filter ℝ)} {N₁ : MovingProbes P₂ (atTop : Filter ℝ)}
    {R₁ : NeutralRing G₁ E₁ F₁ Y₂} {m₁ : E₁ →ₗ[ℂ] ℂ} {ξ u : ℂ}
    {X₁ K₁ : Type} [MeasurableSpace X₁] [TopologicalSpace X₁]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    {T₁ : SmoothPair X₁ K₁} {S₁ : MagneticScales} {ι₁ : Type} {ν : Filter ι₁} [ν.NeBot]
    {k₁ : ι₁ → (EuclideanSpace ℝ (Fin 4)) × (EuclideanSpace ℝ (Fin 4)) → ℂ}
    (A₁ : MagneticComparison R₁ M₁ N₁ m₁ ξ S₁ T₁ u ν k₁)
    (M : PairFields C₀ φ one S A₁.local_reading)

theorem trace_probe (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (resolved Ψ).Local g q.positive hookTests)
    (cyclic : ((resolved Ψ).build g q.positive hookTests loc).HilbertCyclic)
    (eq : q.physical = Z₀.fields.susy) (M₀ : SpinMultiplet C₀ B₀ R₀)
    (tensor : M₀.tensorFields) (charge : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ)
    (encode : Hook.S → τ)
    (split : splitTests C₀ encode)
    (fields : GradedLabels M₀ Ψ q encode)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (spin : spinMatch B₀ T)
    (A E T₀ W J : Type)
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    (D₀ : SphereModes A)
    (K : Momentum → ArcGradient C₀ φ M.embed E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E)
    (hv : C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum ≠ 0)
    {L : Finset UniformGradient.Chart} (p : Probe L)
    (data :
        let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
        let h := fields.probe_fields eq split tensor scalar hn v (companion p) p.w
        let x := compactSite (q := q) (F := resolved Ψ) (same_rotations eq (rotations M₀ tensor)) h
        trace_expansion (Ψ := Ψ) (q := q) M₀ M eq scalar k hn T T₀ W J D₀ K fp cut
          p.spinor (companion p) p.w x (X p.spinor p.w) (Y₁ p.spinor p.w)) :
    let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
    let h := fields.probe_fields eq split tensor scalar hn v (companion p) p.w
    let x := compactSite (q := q) (F := resolved Ψ) (same_rotations eq (rotations M₀ tensor)) h
    let f := fun e => cut p.w e (X p.spinor p.w)
    let g' := fun e => cut p.w e (Y₁ p.spinor p.w)
    let J' := collisionFamily (active_gradient D₀ M scalar k hn K fp) fp cut
    startIdentity v p x J' f g' ∧ transferBounds hv p x f g' ∧
      timelikeSites (physicalProj m Spectral.timelike) hv p x x f g' := by
  intro v actual x f g' J'
  have hx : siteComponents (resolved Ψ) (fields.probes φ one v p.spinor p.w) v x :=
    compact_components (F := resolved Ψ) (q := q) (same_rotations eq (rotations M₀ tensor)) actual
  have par := fields.probe_parity φ one v p.spinor p.w
  have boundary : edge_trace C₀ φ p.spinor p.w (inwardU x) := by
    intro d hd t u hu ht
    exact edge_probe (P₀ := Ψ) q eq loc M₀ tensor charge cap scalar k hn invar split fields
      rfl (companion p) hx p.unit p.spatial d hd t hu ht
  have pair := trace_site (Ψ := Ψ) (q := q) (x := x) (M := M) (cut := cut)
    (D := D₀) (fp := fp) (K := K) (X := X p.spinor p.w) (Y₁ := Y₁ p.spinor p.w)
    (T := T₀) (W := W) (J := J) M₀ eq scalar k hn T loc p hx boundary
      (fun W => fixed_error fields W eq split loc cyclic p.spatial p.unit hx par.1 par.2.1) data
  have powers := site_data (P := Ψ) (p := p) (v := v) (ℓ := fields.probes φ one v p.spinor p.w)
    M₀ q eq split tensor charge cap scalar k hn (fields.scalar_even invar) rfl spin invar actual
  refine ⟨pair.1,?_⟩
  exact arc_transfer (Ψ := Ψ) (x := x) (fp := fp) (X := X p.spinor p.w)
    (Y₁ := Y₁ p.spinor p.w) (read := cut p.w) q T unit mul strong (motion_match (P := Ψ) q eq spin)
    loc (fun k => fields.turns split tensor spin k.val) (fields.variations eq split)
    (dotted_law (P := Ψ) q eq spin charge) hv p (fields.probes φ one v p.spinor p.w) hx
    par.1 par.2.1 par.2.2.1 par.2.2.2 powers.1 powers.2 pair.2

#print axioms XuGap.EnergyUnits.trace_probe
end EnergyUnits
end XuGap
