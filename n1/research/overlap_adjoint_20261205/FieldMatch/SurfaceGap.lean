import CommonAlmost
import SurfaceIdentity
import SurfaceClosed

/-!
# A common conull gap implication from local current surfaces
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

theorem gap_of_current_surfaces :
    ∃ list : CommonPairs, ∀ {X E : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {vac : Set X → E}
    {grid : ℕ → clusterSphere × ℝ} {threshold : commonIndex list → ℝ}
    {entries : commonIndex list → ℕ → ℕ → ℕ → X → ℝ},
    DenseRange grid → (∀ s, MeasurableSet s → ‖vac s‖^2 = μ.real s) →
    (∀ i, commonAmbient μ vac grid (threshold i) (entries i)) →
    ∀ᵐ x ∂μ, ∀ {H : Type} {V τ : Type} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {J₀ : JointSpectrum H} {Z₀ : ContinuumSector J₀ G ι}
    {F₀ : PointMultiplet Z₀.fields.susy V τ} {C₀ : MultipletChart Z₀ F₀}
    {B₀ : SpinKinematics Z₀.action} {R₀ : SpinSlots 1 5 →ₗ[ℂ] V}
    {φ one : V} {s : Sector J₀.resolution.smooth} {m : Motion s}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {S : DottedSpin Y Z}
    {G₁ E₁ F₁ Y₂ I₁ J₁ : Type} [Group G₁] [MeasurableSpace G₁] [MeasurableMul₂ G₁] [MeasurableInv G₁]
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
    (g : Generators m) (Ψ : PointFamily m Λ)
    (pos : ∀ v, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (loc : (resolved Ψ).Local g pos hookTests)
    (C : Currents ((resolved Ψ).build g pos hookTests loc))
    (cyc : ((resolved Ψ).build g pos hookTests loc).HilbertCyclic)
    (rows : CurrentSurfaces g ((resolved Ψ).build g pos hookTests loc))
    (ground : s.Ω = Z₀.fields.vacuum)
    (agree : surfaceMatches rows Z₀.fields.susy),
    let q : Charges g Ψ.grade := chargeOfSurface rows pos cyc
    let eq : q.physical = Z₀.fields.susy := surface_identifies rows pos cyc Z₀.fields.susy
      (fun i => by rw [ground]; exact (Z₀.vacuum_susy i).1) agree
    ∀ (M₀ : SpinMultiplet C₀ B₀ R₀)
    (_tensor : M₀.tensorFields) (_charge : B₀.chargeLaw) (_cap : CapLift Z₀.action)
    (scalar : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (_invar : ∀ r, M₀.act r φ = φ)
    (o : Bool) {κ : ℝ} (_hk : κ ≠ 0) (_a : Packet) (encode : Hook.S → τ)
    (_split : splitTests C₀ encode)
    {stressField : D1.Vec → D1.Vec → V}
    (_symm : ∀ u v, stressField u v = stressField v u)
    (_id : D1.Stress (sameFields eq F₀) stressField κ)
    (_stressId : ∀ f ∈ Hook.compactTests, ∀ j k,
      D1.tested (sameFields eq F₀) (encode f) (D1.cart2 stressField j k) = (C.T j k f).act)
    (_axialId : ∀ f ∈ Hook.compactTests, ∀ j,
      D1.tested (sameFields eq F₀) (encode f) (D1.cart (D1.J (sameFields eq F₀)) j) =
        Hook.sg j • (C.J j f).act)
    (_stress : C.StressLaw) (_cons : Hook.Conserved C.T)
    (fields : GradedLabels M₀ Ψ q encode)
    (_matched : commonMatch list fields φ grid threshold entries x)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (_unit : ∀ v, T 1 v = v) (_mul : ∀ h k v, T (h*k) v = T h (T k v))
    (_strong : ∀ v, Continuous (fun h => T h v))
    (_spin : spinMatch B₀ T)
    (A T₀ W J : Type)
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W] [Module ℂ W]
    (fp : FinitePart)
    (_data : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ probes : Finset (Probe L),
      ∀ N : Finset UniformGradient.Chart, Covered N → ∀ strict : Finset (Probe N),
      ∃ (D₀ : SphereModes A) (B : Momentum → ArcWilson C₀ M.embed true (first_integral C₀ φ)),
      (∀ p ∈ probes,
        cluster_arc (Ψ := Ψ) (q := q) M₀ M eq scalar k hn T T₀ W J D₀ B fp
          p.spinor (companion p) p.w) ∧
      (∀ p ∈ strict,
        cluster_arc (Ψ := Ψ) (q := q) M₀ M eq scalar k hn T T₀ W J D₀ B fp
          p.spinor (companion p) p.w)),
    let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
    let r := (M.data scalar k hn).reference fp
    ClosedSurfaceLaws rows q ∧ M.z ≠ 0 ∧
      (∀ e : ℝ, 0 ≤ e →
        (∀ᶠ t in atTop, Integrable (angular_pair C₀ φ e t) direction_law) ∧
        fp.HasValue (angular_mean C₀ φ e) (C₀.full (M.embed (r.Φ.part fp ())) e) ∧
        fp.HasValue (angular_mean C₀ φ e)
          (v^2 • J₀.cut e + bandAct (Z₀.spinBandBar e (conj M.z)) true (C₀.full (M.embed r.v) e))) ∧
      v^2 = ξ ∧ v ≠ 0 ∧
      u = v^2 * (S₁.profiles T₁ : ℂ) ∧
      S₁.numerator T₁ / (S₁.upper * S₁.profiles T₁) ≤ (v^2).re ∧ (v^2).im = 0 ∧
      M.embed (r.Φ.part fp ()) - v^2 • one = F₀.rightHook.q M.z (M.embed r.v) ∧
      (∀ i l : J₀.resolution.smooth,
        C₀.partForm i l false (M.embed (r.Φ.part fp ())) - v^2 * ⟪i,l⟫_ℂ =
          descentPhase * (C₀.partForm (Z₀.coreQ (conj M.z) i) l true (M.embed r.v) +
            C₀.partForm i (Z₀.coreBar (conj M.z) l) true (M.embed r.v))) ∧
      (∀ e : ℝ, 0 ≤ e → C₀.part false e (M.embed (r.Φ.part fp ())) - v^2 • J₀.cut e =
        bandAct (Z₀.spinBandBar e (conj M.z)) true (C₀.part true e (M.embed r.v))) ∧
      (∀ e : ℝ, 0 < e → ‖C₀.part false e (M.embed (r.Φ.part fp ())) - v^2 • J₀.cut e‖ ≤
        4 * Real.sqrt e * Real.sqrt (spinRay M.z 0) * ‖C₀.part true e (M.embed r.v)‖) ∧
      Tendsto (fun e => C₀.part false e (M.embed (r.Φ.part fp ())) - v^2 • J₀.cut e)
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
  obtain ⟨list,base⟩ := gap_on_common_set
  refine ⟨list,?_⟩
  intro X E _ μ _ _ _ vac grid threshold entries dense mass ambient
  filter_upwards [base dense mass ambient] with x hx
  intro H V τ Λ _ _ _ _ _ G ι _ _ _ J₀ Z₀ F₀ C₀ B₀ R₀ φ one s m Y _ _ S
    G₁ E₁ F₁ Y₂ I₁ J₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P₁ P₂ M₁ N₁ R₁ m₁ ξ u
    X₁ K₁ _ _ _ _ T₁ S₁ ι₁ ν _ k₁ A₁ M g Ψ pos loc C cyc rows ground agree q eq M₀ tensor charge cap
    scalar k hn invar o κ hk a encode split stressField symm id stressId axialId
    stress cons fields matched T unit mul strong spin A T₀ W J _ _ _ _ _ _ _ fp data
  refine ⟨surface_laws rows pos cyc,?_⟩
  exact hx A₁ M g Ψ q loc C eq M₀ tensor charge cap scalar k hn invar
    o hk a encode split symm id stressId axialId stress cons cyc fields matched
    T unit mul strong spin A T₀ W J fp data

#print axioms XuGap.EnergyUnits.gap_of_current_surfaces

end EnergyUnits
end XuGap
