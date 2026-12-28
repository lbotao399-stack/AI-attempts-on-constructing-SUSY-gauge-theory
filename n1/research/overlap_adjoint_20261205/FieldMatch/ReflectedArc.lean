import RadialGap
import WilsonRepresent

/-!
# Read the dotted tensors at small energy and the primitive at every energy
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

def reflectedGradient {l : Y →ₗ[ℂ] V}
    (N : Momentum → ArcWilson C₀ l true (first_integral C₀ φ)) (b : ℕ)
    (w : Momentum) : ArcGradient C₀ φ l (Op H) where
  first := N w
  i := (wilsonEmbedding C₀ b).comp l
  ray := reflectedPair C₀ φ b w
  lin := wilsonLinear (wilsonRepresentative J₀ b (wilsonN C₀ φ (1,0) w))
    (wilsonRepresentative J₀ b (wilsonN C₀ φ (0,1) w))
  radial z t _ := wilson_pair_field _ _ z t

omit [MeasurableSpace G] in
theorem reflected_tensor {T : SL2 → H ≃ₗᵢ[ℂ] H} {n : ℕ} {u : V}
    (h : tensorCut T (resolved Ψ) n (C₀.full u)) (b : ℕ) :
    tensorCut T (resolved Ψ) n (fun e => weightedCut J₀ (b+1) e (wilsonEmbedding C₀ b u)) := by
  obtain ⟨r,A,w,ha,he⟩ := h
  refine ⟨r,A,w,ha,?_⟩
  filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with e h₁ h₂
  intro h' x y
  rw [wilson_low C₀ b u h' (le_of_lt h₂)]
  exact h₁ h' x y

omit [MeasurableSpace G] in
theorem reflected_point {T : SL2 → H ≃ₗᵢ[ℂ] H} {z : Z} {u v : V}
    (h : pointExpansion T (resolved Ψ) (rayAxis z) 2 (C₀.full (u+v))) :
    ∀ᶠ b : ℕ in atTop, pointExpansion T (resolved Ψ) (rayAxis z) 2
      (fun e => weightedCut J₀ (b+1) e (wilsonEmbedding C₀ b u + wilsonEmbedding C₀ b v)) := by
  obtain ⟨r,l,c,p,hc,he⟩ := h
  filter_upwards [wilson_high C₀ (u+v)] with b hb
  refine ⟨r,l,c,p,hc,?_⟩
  intro e h'
  rw [← map_add]
  exact (hb e h').trans (he e h')

def reflected_arc (T₀ : SpinMultiplet C₀ B₀ R₀)
    (M : PairFields C₀ φ one S D₁) (eq : q.physical = Z₀.fields.susy)
    (h : PointScalar F₀ φ) (k : ScalarIdentity F₀ one) (hn : C₀.normalizedUnit one)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H) (T W J : Type) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] (D : SphereModes A)
    (N : Momentum → ArcWilson C₀ M.embed true (first_integral C₀ φ)) (fp : FinitePart)
    (z : Z) (hz : det z (perp z) = 1) (w : Momentum) : Prop :=
  reflectedRays C₀ s.Ω φ w ∧ reflectedExpansion C₀ s.Ω false (wilsonM C₀ R₀ φ z w) ∧
  ∃ (R : RotationFields Y) (A' : RotationTests T) (φ' : T →ₗ[ℂ] Y →ₗ[ℂ] W)
    (L : PointBoost R.q) (shell : RotationShell R A' φ' J)
    (d : DottedFrame S z R.q) (a : PhysicalFrame M d L shell)
    (second : ArcWilson C₀ M.embed false (second_integral C₀ R₀ φ z)),
    let r := (M.data h k hn).reference fp
    let G := active_gradient D M h k hn (reflectedGradient N 0) fp w
    let C := (PhysicalFrame.derive (Ψ := Ψ) q a eq h k hn fp hz).collision G
    let U := arc_motion (P := Ψ) T₀ q (N w) second D M.separates a.charges eq h hz
    let G' := U.read a.charges
    (∀ n, d.act (S.component n r.v) ≠ 0 →
      tensorCut spin (resolved Ψ) n (C₀.full (M.embed (d.act (S.component n r.v))))) ∧
    regular_arcs (N w) second ∧ finite_modes D a.U ∧
    pointExpansion spin (resolved Ψ) (rayAxis z) 2
      (C₀.full (M.embed C.primitive + M.embed (G'.primitive fp w))) ∧
    (∀ y, L.parity y = y → SingleParity F₀ false (M.embed y))

#print axioms XuGap.EnergyUnits.reflected_tensor
#print axioms XuGap.EnergyUnits.reflected_point

end EnergyUnits
end XuGap
