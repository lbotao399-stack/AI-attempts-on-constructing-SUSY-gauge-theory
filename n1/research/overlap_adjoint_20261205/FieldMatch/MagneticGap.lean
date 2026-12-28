import ExcitedRelation
import FrameExpansion
import MultipletGap

/-!
# One threshold from the physical multiplet and a common magnetic comparison

Both orientations use the same primitive of the centered scalar product.
No separate nonzero vacuum value, root equation or reference collision
descent is an input. The continuum chart, neutral exactness, magnetic
estimates, charge identifications and the remaining tensor and Wilson
data are hypotheses.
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

variable {Y I : Type} [AddCommGroup Y] [Module ℂ Y]
    {P : Separated I Y} {S : DottedSpin Y Z}

variable {G₁ E₁ F₁ Y₂ I₁ J₁ : Type} [Group G₁] [MeasurableSpace G₁] [MeasurableMul G₁]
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
    (D₁ : NeutralData A₁.local_reading S P)

theorem gap_of_magnetic_fields (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (resolved Ψ).Local g q.positive hookTests)
    (C : Currents ((resolved Ψ).build g q.positive hookTests loc))
    (eq : q.physical = Z₀.fields.susy) (M₀ : SpinMultiplet C₀ B₀ R₀)
    (tensor : M₀.tensorFields) (charge : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (split : splitTests C₀ encode)
    {stressField : D1.Vec → D1.Vec → V}
    (symm : ∀ u v, stressField u v = stressField v u)
    (id : D1.Stress (sameFields eq F₀) stressField κ)
    (stressId : ∀ f ∈ Hook.compactTests, ∀ j k,
      D1.tested (sameFields eq F₀) (encode f) (D1.cart2 stressField j k) = (C.T j k f).act)
    (axialId : ∀ f ∈ Hook.compactTests, ∀ j,
      D1.tested (sameFields eq F₀) (encode f) (D1.cart (D1.J (sameFields eq F₀)) j) =
        Hook.sg j • (C.J j f).act)
    (stress : C.StressLaw) (cons : Hook.Conserved C.T)
    (cyclic : ((resolved Ψ).build g q.positive hookTests loc).HilbertCyclic)
    (fields : GradedLabels M₀ Ψ q encode)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (spin : spinMatch B₀ T)
    (obs : VacuumMatch C₀ φ one S P D₁.a D₁.one)
    (Ω A B E T₀ W J O : Type) [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    (D₀ : AngularExpansion Ω A B)
    (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E)
    (data : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ p : Probe L,
        let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
        let h := fields.probe_fields eq split tensor scalar hn v (companion p) p.w
        let x := compactSite (q := q) (F := resolved Ψ) (same_rotations eq (rotations M₀ tensor)) h
        frame_expansion (q := q) (F := resolved Ψ) T T₀ W J O K fp cut (D₁.reference fp) p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w)) :
    let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
    let r := D₁.reference fp
    v^2 = ξ ∧ v ≠ 0 ∧
      u = v^2 * (S₁.profiles T₁ : ℂ) ∧
      S₁.numerator T₁ / (S₁.upper * S₁.profiles T₁) ≤ (v^2).re ∧ (v^2).im = 0 ∧
      obs.embed (r.Φ.part fp ()) - v^2 • one = F₀.rightHook.q obs.z (obs.embed r.v) ∧
      (∀ i l : J₀.resolution.smooth,
        C₀.partForm i l false (obs.embed (r.Φ.part fp ())) - v^2 * ⟪i,l⟫_ℂ =
          descentPhase * (C₀.partForm (Z₀.coreQ (conj obs.z) i) l true (obs.embed r.v) +
            C₀.partForm i (Z₀.coreBar (conj obs.z) l) true (obs.embed r.v))) ∧
      (∀ e : ℝ, 0 ≤ e → C₀.part false e (obs.embed (r.Φ.part fp ())) - v^2 • J₀.cut e =
        bandAct (Z₀.spinBandBar e (conj obs.z)) true (C₀.part true e (obs.embed r.v))) ∧
      (∀ e : ℝ, 0 < e → ‖C₀.part false e (obs.embed (r.Φ.part fp ())) - v^2 • J₀.cut e‖ ≤
        4 * Real.sqrt e * Real.sqrt (spinRay obs.z 0) * ‖C₀.part true e (obs.embed r.v)‖) ∧
      Tendsto (fun e => C₀.part false e (obs.embed (r.Φ.part fp ())) - v^2 • J₀.cut e)
        (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      physicalMeasure m = J₀.μ ∧
    ∃ d : ℝ, 0 < d ∧ ((s.Ω:H), (0:H)) ∈ s.G.graph ∧
      (∀ i, D1.values (sameFields eq F₀) stressField (chartRead C₀) o κ i (2*d) = 0) ∧ s.HP d = 0 ∧
      (∀ v : H, s.P d v = ⟪(s.Ω:H),v⟫_ℂ • (s.Ω:H)) ∧
      (∀ z ∈ jointSupport (physicalMeasure m),
        z = 0 ∨ (0 ≤ z.1 ∧ d^2 ≤ z.1^2 - ‖z.2‖^2)) ∧
      J₀.HP d = 0 ∧
      LinearMap.range (J₀.cut d).toLinearMap =
        Submodule.span ℂ ({(Z₀.fields.vacuum : H)} : Set H) ∧
      ∀ z ∈ jointSupport J₀.μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  intro v r
  obtain ⟨root,nz,period,floor,imag⟩ :=
    magnetic_reading (Ψ := Ψ) q A₁ D₁ eq scalar k hn obs fp
  refine ⟨root,nz,period,floor,imag,?_,?_,?_,?_,?_,same_measure (P := Ψ) q eq,?_⟩
  · rw [root]
    exact reference_field r obs
  · rw [root]
    exact reference_point r obs k hn
  · rw [root]
    exact fun _ he => reference_band r obs k hn he
  · rw [root]
    exact fun _ he => reference_cost r obs k hn he
  · rw [root]
    exact reference_limit r obs k hn
  refine gap_of_multiplet g Ψ q loc C eq M₀ tensor charge cap scalar k hn invar o hk a
    encode split symm id stressId axialId stress cons cyclic fields T unit mul strong spin
    v rfl nz Ω A B I Y E T₀ W J O D₀ P S
    (fun r => (D₁.reference fp).gradient (K r)) fp cut X Y₁ ?_
  intro L covered p
  exact ⟨ξ,frame_tensor T (data L covered p)⟩

#print axioms XuGap.EnergyUnits.gap_of_magnetic_fields
end EnergyUnits
end XuGap
