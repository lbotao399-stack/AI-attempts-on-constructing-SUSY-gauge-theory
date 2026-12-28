import TraceProbe

/-!
# Gap implication with no separate pointwise remainder assumptions

Only after obtaining the two finite probe lists do we need one system
of angular and radial primitives for their union. The reflected
comparison and the angular trace can be chosen separately at each probe.
For the six-plane option at interior energies the boundary identity
follows from locality, spectrum and the matched single fields.
The reflected case derives growth for the actual subtraction. A single
fixed reflected integral may be used with no decay rate. No uniform
constant over all possible finite sphere covers is required.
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

theorem gap_of_trace_fields (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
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
    (A E T₀ W J : Type)
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    (fp : FinitePart)
    (data : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ probes : Finset (Probe L),
      ∀ N : Finset UniformGradient.Chart, Covered N → ∀ strict : Finset (Probe N),
      ∃ (D₀ : SphereModes A) (K : Momentum → ArcGradient C₀ φ M.embed E)
        (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E),
      (∀ p ∈ probes,
        let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
        let h := fields.probe_fields eq split tensor scalar hn v (companion p) p.w
        let x := compactSite (q := q) (F := resolved Ψ) (same_rotations eq (rotations M₀ tensor)) h
        trace_expansion (Ψ := Ψ) (q := q) M₀ M eq scalar k hn T T₀ W J D₀ K fp cut
          p.spinor (companion p) p.w x (X p.spinor p.w) (Y₁ p.spinor p.w)) ∧
      (∀ p ∈ strict,
        let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
        let h := fields.probe_fields eq split tensor scalar hn v (companion p) p.w
        let x := compactSite (q := q) (F := resolved Ψ) (same_rotations eq (rotations M₀ tensor)) h
        trace_expansion (Ψ := Ψ) (q := q) M₀ M eq scalar k hn T T₀ W J D₀ K fp cut
          p.spinor (companion p) p.w x (X p.spinor p.w) (Y₁ p.spinor p.w))) :
    let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
    let r := (M.data scalar k hn).reference fp
    M.z ≠ 0 ∧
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
  intro v r
  let obs := PairFields.observer (Ψ := Ψ) q M eq scalar k hn
  obtain ⟨root,nz,period,floor,imag⟩ :=
    magnetic_reading (Ψ := Ψ) q A₁ (M.data scalar k hn) eq scalar k hn obs fp
  refine ⟨M.nonzero,?_,root,nz,period,floor,imag,?_,?_,?_,?_,?_,same_measure (P := Ψ) q eq,?_⟩
  · intro e he
    refine ⟨(M.estimates scalar he).1,M.operator_part scalar k hn fp he,?_⟩
    rw [root]
    exact M.operator_relation scalar k hn fp he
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
  have raw : PhysicalHook.Primaries (sameFields eq F₀) C encode stressField :=
    ⟨fields.derivative eq loc,stressId,axialId⟩
  obtain ⟨L,hL,tests,N,hN,strict,finish⟩ :=
    stress_compact g (resolved Ψ) q loc C (sameFields eq F₀) o hk a encode (chartRead C₀)
      (fun _ ht => chartSmears (P := Ψ) q eq split a ht)
      (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ _ => rfl) symm id raw stress cons cyclic
      (fields.variations eq split) T unit mul strong (motion_match (P := Ψ) q eq spin)
      (axial_spin (P := Ψ) M₀ q eq split spin raw)
  obtain ⟨D₀,K,cut,X,Y₁,coarse,fine⟩ := data L hL tests N hN strict
  let A' := active_gradient D₀ M scalar k hn K fp
  let U := fun z w e => cut w e (X z w)
  let V' := fun z w e => cut w e (Y₁ z w)
  have evaluate := fun I (p : Probe I) =>
    trace_probe A₁ M g Ψ q loc cyclic eq M₀ tensor charge cap scalar k hn invar encode split
      fields T unit mul strong spin A E T₀ W J D₀ K fp cut X Y₁ nz p
  obtain ⟨d,hd,zero,hp,hr,spec⟩ := finish (fieldRotations M₀ tensor)
    (same_rotations eq (rotations M₀ tensor)) v nz (fields.probes φ one v)
    (collisionFamily A' fp cut) U V'
    (fun p hp => ⟨fields.probe_fields eq split tensor scalar hn v (companion p) p.w,
      (evaluate L p (coarse p hp)).1,(evaluate L p (coarse p hp)).2.1⟩)
    (fun p hp => ⟨fields.probe_fields eq split tensor scalar hn v (companion p) p.w,evaluate N p (fine p hp)⟩)
  refine ⟨d,hd,?_,?_,hp,rank_one hd.le hr,?_,common_gap (P := Ψ) q eq hd hp⟩
  · have h := s.action s.Ω
    rw [s.ground] at h
    exact h
  · intro i
    rw [D1.values,trace_kernel hk symm id o]
    exact zero i
  have future := (physical_spectrum q T unit mul strong (motion_match (P := Ψ) q eq spin)).2.2.2.2.1
  intro z hz
  exact (spec z hz).imp_right (fun h => ⟨(norm_nonneg _).trans (future z hz),h⟩)

#print axioms XuGap.EnergyUnits.gap_of_trace_fields
end EnergyUnits
end XuGap
