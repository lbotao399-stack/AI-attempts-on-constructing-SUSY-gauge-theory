import TensorShift
import StressGap
import CompactDerivative
import ProbeMatch
import GeneratedProbes

/-!
# One mass threshold for both readings of the same physical multiplet

The nonzero scalar vacuum expectation and the unprojected tensor expansion
remain explicit inputs. The boost weights, low powers, motion, dotted
charges, axial covariance, compact derivatives, real smears and field rotations
follow on the shared domain. The conserved stress may have a trace.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 3200000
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

theorem gap_of_multiplet (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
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
    (v : ℂ) (val : C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum = v)
    (hv : v ≠ 0)
    (Ω A B I Y E T₀ W J O : Type) [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    (D₀ : AngularExpansion Ω A B) (P : Separated I Y) (S : DottedSpin Y Z)
    (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E)
    (data : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ p : Probe L,
        let h := fields.probe_fields eq split tensor scalar hn v (companion p) p.w
        let x := compactSite (q := q) (F := resolved Ψ) (same_rotations eq (rotations M₀ tensor)) h
        ∃ ξ, tensorExpansion (q := q) (F := resolved Ψ) T T₀ W J O K fp cut ξ p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w)) :
    ∃ d : ℝ, 0 < d ∧ ((s.Ω:H), (0:H)) ∈ s.G.graph ∧
      (∀ i, D1.values (sameFields eq F₀) stressField (chartRead C₀) o κ i (2*d) = 0) ∧ s.HP d = 0 ∧
      (∀ v : H, s.P d v = ⟪(s.Ω:H),v⟫_ℂ • (s.Ω:H)) ∧
      (∀ z ∈ jointSupport (physicalMeasure m),
        z = 0 ∨ (0 ≤ z.1 ∧ d^2 ≤ z.1^2 - ‖z.2‖^2)) ∧
      J₀.HP d = 0 ∧
      LinearMap.range (J₀.cut d).toLinearMap =
        Submodule.span ℂ ({(Z₀.fields.vacuum : H)} : Set H) ∧
      ∀ z ∈ jointSupport J₀.μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  have raw : PhysicalHook.Primaries (sameFields eq F₀) C encode stressField :=
    ⟨fields.derivative eq loc, stressId, axialId⟩
  obtain ⟨d,hd,ground,zero,hp,rank,spec⟩ :=
    gap_of_conserved_fields g (resolved Ψ) q loc C (sameFields eq F₀) o hk a encode (chartRead C₀)
      (fun _ ht => chartSmears (P := Ψ) q eq split a ht)
      (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ _ => rfl) symm id raw stress cons cyclic
      (fields.variations eq split) T unit mul strong (motion_match (P := Ψ) q eq spin)
      (fun k => fields.turns split tensor spin k.val) (dotted_law (P := Ψ) q eq spin charge)
      (axial_spin (P := Ψ) M₀ q eq split spin raw) (fieldRotations M₀ tensor)
      (same_rotations eq (rotations M₀ tensor)) v (v^2) (pow_ne_zero _ hv) rfl
      (fields.probes φ one v) Ω A B I Y E T₀ W J O
      D₀ P S K fp cut X Y₁ (by
        intro L covered p
        have actual := fields.probe_fields eq split tensor scalar hn v (companion p) p.w
        obtain ⟨p₀,p₁,p₂,p₃⟩ := fields.probe_parity φ one v p.spinor p.w
        obtain ⟨_,expansion⟩ := data L covered p
        exact ⟨actual,tensor_shift T expansion (v^2),p₀,p₁,p₂,p₃,
          site_data (P := Ψ) (p := p) M₀ q eq split tensor charge cap scalar k hn (fields.scalar_even invar) val spin invar actual⟩)
  refine ⟨d,hd,ground,?_,hp,rank,spec,common_gap (P := Ψ) q eq hd hp⟩
  intro i
  rw [D1.values,trace_kernel hk symm id o]
  exact zero i

#print axioms XuGap.EnergyUnits.gap_of_multiplet
end EnergyUnits
end XuGap
