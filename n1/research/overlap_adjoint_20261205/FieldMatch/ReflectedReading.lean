import ReflectedArc
import WilsonPrimitive

/-!
# From three reflected scalar tests to the exact physical interior fields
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
variable {A T W J : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    {B₀ : SpinKinematics Z₀.action} {R₀ : SpinSlots 1 5 →ₗ[ℂ] V}
    {D : SphereModes A} {M : PairFields C₀ φ one S D₁}
    {fp : FinitePart}
    {L₀ : Finset UniformGradient.Chart} {v : ℂ} {ℓ : Fin 4 → Λ}

def reflectedReading (M₀ : SpinMultiplet C₀ B₀ R₀)
    (M : PairFields C₀ φ one S D₁) (eq : q.physical = Z₀.fields.susy)
    (tensor : M₀.tensorFields) (scalar : PointScalar F₀ φ) (k : ScalarIdentity F₀ one)
    (hn : C₀.normalizedUnit one) {encode : Hook.S → τ} (split : splitTests C₀ encode)
    (fields : GradedLabels M₀ Ψ q encode)
    (U : SL2 → H ≃ₗᵢ[ℂ] H) (T W J : Type) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] (D : SphereModes A)
    (N : Momentum → ArcWilson C₀ M.embed true (first_integral C₀ φ)) (fp : FinitePart)
    (b : ℕ) (z : Z) (w : Momentum) (X Y₁ : Op H) : Prop :=
  ∀ hz : det z (perp z) = 1,
    let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
    let h := fields.probe_fields eq split tensor scalar hn v hz w
    let x := compactSite (q := q) (F := resolved Ψ) (same_rotations eq (rotations M₀ tensor)) h
    interior_expansion (Ψ := Ψ) (q := q) M₀ M eq scalar k hn U T W J D (reflectedGradient N b)
      fp (fun _ => weightedCut J₀ (b+1)) z hz w x X Y₁

theorem reflected_reading (M₀ : SpinMultiplet C₀ B₀ R₀)
    (eq : q.physical = Z₀.fields.susy)
    (loc : (resolved Ψ).Local g q.positive hookTests)
    (tensor : M₀.tensorFields) (charge : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ) {encode : Hook.S → τ}
    (split : splitTests C₀ encode)
    (fields : GradedLabels M₀ Ψ q encode)
    (cyclic : ((resolved Ψ).build g q.positive hookTests loc).HilbertCyclic)
    {U : SL2 → H ≃ₗᵢ[ℂ] H}
    {N : Momentum → ArcWilson C₀ M.embed true (first_integral C₀ φ)} (p : Probe L₀)
    (data : reflected_arc (Ψ := Ψ) (q := q) M₀ M eq scalar k hn U T W J D N fp
      p.spinor (companion p) p.w) :
    ∀ᶠ b : ℕ in atTop, ∃ X Y₁, reflectedReading (Ψ := Ψ) (q := q) M₀ M eq tensor scalar k hn
      split fields U T W J D N fp b p.spinor p.w X Y₁ := by
  obtain ⟨odd,ev,R,A',φ',L,shell,d,a,second,raw,ord,modes,pt,even⟩ := data
  have hN := wilson_rays (P₀ := Ψ) q eq loc M₀ tensor charge cap scalar k hn invar split fields
    cyclic p.unit p.spatial odd
  have hM := wilson_even (P₀ := Ψ) q eq loc M₀ tensor charge cap scalar k hn invar split fields
    cyclic (companion p) p.unit p.spatial ev
  filter_upwards [hN,hM,reflected_point (C₀ := C₀) pt] with b hn' hm' pt'
  let K := reflectedGradient N b
  let G := active_gradient D M scalar k hn K fp p.w
  let frame := PhysicalFrame.derive (Ψ := Ψ) q a eq scalar k hn fp (companion p)
  let C := frame.collision G
  let U' := arc_motion (P := Ψ) M₀ q (N p.w) second D M.separates a.charges eq scalar (companion p)
  let G' := U'.read a.charges
  let W₁ := wilsonRepresentative J₀ b (wilsonM C₀ R₀ φ p.spinor p.w)
  have ptB : pointExpansion U (resolved Ψ) (rayAxis p.spinor) 2
      (fun e => weightedCut J₀ (b+1) e
        (wilsonEmbedding C₀ b (M.embed C.primitive) +
         wilsonEmbedding C₀ b (M.embed (G'.primitive fp p.w)))) := by
    have e : C.primitive = (frame.collision
        (active_gradient D M scalar k hn (reflectedGradient N 0) fp p.w)).primitive :=
      frame.fixed_primitive G _
    rw [e]
    exact pt'
  refine ⟨collisionEven C G' W₁,collisionHigh G d,?_⟩
  intro hz v actual x
  have hx : siteComponents (resolved Ψ) (fields.probes φ one v p.spinor p.w) v x :=
    compact_components (F := resolved Ψ) (q := q) (same_rotations eq (rotations M₀ tensor)) actual
  have pair (e : ℝ) (he : 0 < e) (t : ℝ) :=
    radial_products (P₀ := Ψ) q eq loc M₀ tensor charge cap scalar k hn invar split fields
      rfl hz hx p.unit p.spatial e he t (wilson_path p.w) (wilson_positive p.spatial)
  refine ⟨R,A',φ',L,shell,d,a,second,W₁,rfl,rfl,?_,ord,modes,?_,ptB,?_,even,?_⟩
  · intro n hn
    exact reflected_tensor (C₀ := C₀) (raw n hn) b
  · exact ⟨1,b+1+(b+1),zero_le_one,fun e he => by
      rw [one_mul]
      exact weighted_cut_price J₀ (b+1) he.le⟩
  · exact fun e he t ht => (hm' t ht e he).trans (pair e he t).2.limUnder_eq
  exact Eventually.of_forall fun e he =>
    ⟨fun y => wilson_low C₀ b (M.embed y) he.1 he.2,
      fun t ht => (hn' p.spinor hz t ht e he.1).trans (pair e he.1 t).1.limUnder_eq⟩

#print axioms XuGap.EnergyUnits.reflected_reading

end EnergyUnits
end XuGap
