import LocalBounds.DirectionGap
import LocalBounds.SlotParity
/-! A single action on the original fields and its joint-domain
covariance supply all three measured tensor laws. If the samples also
cover the generators, the two local closure hypotheses disappear. -/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
open Compose UniformGradient
open Continuum (PointFamily Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H : Type} {V τ : Type} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}

theorem Compose.gap_from_slot_action (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (regularFamily Ψ).Local g q.positive hookTests) (C : Currents ((regularFamily Ψ).build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (label : Bool → V → Λ) (h : sampleLabels (F:=regularFamily Ψ) M encode label)
    (a one : V) (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (block : ∀ f ∈ Hook.compactTests, ∀ i j,
      D1.tested M (encode f) (D1.cart2 (D1.fzTensor M κ 0) i j) =
        StressTrace.mixed (fun a b => (C.T a b f).act) i j)
    (axial : ∀ f ∈ Hook.compactTests, ∀ j,
      D1.tested M (encode f) (D1.cart (D1.J M) j) = Hook.sg j • (C.J j f).act)
    (stress : weakStress C g)
    (cyclic : ((regularFamily Ψ).build g q.positive hookTests loc).HilbertCyclic)
    (variations : smearVariations (regularFamily Ψ) q)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (turn : ∀ k : SU2, smearTurns (regularFamily Ψ) q k.val (T k.val)) (law : dottedLaw q T)
    (U₀ : SL2 →* (V ≃ₗ[ℂ] V)) (cov : slotCovariant T M encode U₀)
    (scalar : ∀ r, U₀ r M.X = M.X)
    (vector : ∀ r i j, U₀ r (M.J i j) =
      D1.mix (matrixColumn r i) (D1.jz M (bar (matrixColumn r j))))
    (left : ∀ r i x, U₀ r (M.Q i x) = D1.mix (matrixColumn r i) M.Q (U₀ r x))
    (right : ∀ r j x, U₀ r (M.bar j x) = D1.barz M (bar (matrixColumn r j)) (U₀ r x))
    (v ξ : ℂ)
    (hξ : ξ ≠ 0) (root : v^2 = ξ)
    (hv : ((regularFamily Ψ).point (label false a)).form s.Ω s.Ω = v)
    (B₀ : BoostCover.Tensor 4 0 →ₗ[ℂ] V)
    (base : B₀ (fourDotted (1,0)) = M.Bstar)
    (quartic : ∀ r z, U₀ r (B₀ (fourDotted z)) = B₀ (fourDotted (dottedImage r z)))
    (Ω A B I Y E T₀ W J O : Type) [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    (D₀ : AngularExpansion Ω A B) (P : Separated I Y) (S : DottedSpin Y Z)
    (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E)
    (expansion : ∀ (z : UniformGradient.Z) (w : Momentum), orthogonalFrame z w → ∀ hz : det z (perp z) = 1,
      tensorExpansion (F:=regularFamily Ψ) (q:=q) T T₀ W J O K fp cut ξ z w
        (compactSite (F:=regularFamily Ψ) (q:=q) (spin_action_rotations (F:=regularFamily Ψ) (q:=q) (M:=M) vector left right)
          (frame_samples (F:=regularFamily Ψ) (q:=q) h ha ho (restrictSpin U₀) v hz w)) (X z w) (Y₁ z w)) :
    ∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M
          (D1.fzTensor M κ (StressTrace.shift (D1.fzTensor M κ 0))) (readFromTests (samples_physical loc h)) o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  exact gap_from_frame_expansions g Ψ q loc C M o hk encode
    label h a one ha ho block axial stress cyclic variations T unit mul strong motion
    turn law (slot_component (F:=regularFamily Ψ) (q:=q) (M:=M) cov (slot_vector (F:=regularFamily Ψ) (q:=q) (M:=M) vector)) (restrictSpin U₀)
    (spin_action_rotations (F:=regularFamily Ψ) (q:=q) (M:=M) vector left right) v ξ hξ root hv B₀
    (slot_component (F:=regularFamily Ψ) (q:=q) (M:=M) (X:=fun _ : Unit => M.X) (ρ:=fun _ i => i) cov (fun r _ => scalar (spinTranspose r)))
    (slot_component (F:=regularFamily Ψ) (q:=q) (M:=M) (X:=fun z => B₀ (fourDotted z)) (ρ:=pullSpinor) cov (fun r z => quartic (spinTranspose r) z))
    (slot_primitive (F:=regularFamily Ψ) (q:=q) (M:=M) (A:=U₀) (B:=B₀) h cov unit mul strong motion base quartic)
    Ω A B I Y E T₀ W J O D₀ P S K fp cut X Y₁ expansion

theorem Compose.gap_from_covered_action (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (regularFamily Ψ).Local g q.positive hookTests) (C : Currents ((regularFamily Ψ).build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (label : Bool → V → Λ) (h : sampleLabels (F:=regularFamily Ψ) M encode label)
    (a one : V) (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (block : ∀ f ∈ Hook.compactTests, ∀ i j,
      D1.tested M (encode f) (D1.cart2 (D1.fzTensor M κ 0) i j) =
        StressTrace.mixed (fun a b => (C.T a b f).act) i j)
    (axial : ∀ f ∈ Hook.compactTests, ∀ j,
      D1.tested M (encode f) (D1.cart (D1.J M) j) = Hook.sg j • (C.J j f).act)
    (stress : weakStress C g)
    (cyclic : ((regularFamily Ψ).build g q.positive hookTests loc).HilbertCyclic)
    (cover : sampleCover (F:=regularFamily Ψ) M encode)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (law : dottedLaw q T)
    (U₀ : SL2 →* (V ≃ₗ[ℂ] V)) (cov : slotCovariant T M encode U₀)
    (scalar : ∀ r, U₀ r M.X = M.X)
    (vector : ∀ r i j, U₀ r (M.J i j) =
      D1.mix (matrixColumn r i) (D1.jz M (bar (matrixColumn r j))))
    (left : ∀ r i x, U₀ r (M.Q i x) = D1.mix (matrixColumn r i) M.Q (U₀ r x))
    (right : ∀ r j x, U₀ r (M.bar j x) = D1.barz M (bar (matrixColumn r j)) (U₀ r x))
    (v ξ : ℂ)
    (hξ : ξ ≠ 0) (root : v^2 = ξ)
    (hv : ((regularFamily Ψ).point (label false a)).form s.Ω s.Ω = v)
    (B₀ : BoostCover.Tensor 4 0 →ₗ[ℂ] V)
    (base : B₀ (fourDotted (1,0)) = M.Bstar)
    (quartic : ∀ r z, U₀ r (B₀ (fourDotted z)) = B₀ (fourDotted (dottedImage r z)))
    (Ω A B I Y E T₀ W J O : Type) [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    (D₀ : AngularExpansion Ω A B) (P : Separated I Y) (S : DottedSpin Y Z)
    (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E)
    (expansion : ∀ (z : UniformGradient.Z) (w : Momentum), orthogonalFrame z w → ∀ hz : det z (perp z) = 1,
      tensorExpansion (F:=regularFamily Ψ) (q:=q) T T₀ W J O K fp cut ξ z w
        (compactSite (F:=regularFamily Ψ) (q:=q) (spin_action_rotations (F:=regularFamily Ψ) (q:=q) (M:=M) vector left right)
          (frame_samples (F:=regularFamily Ψ) (q:=q) h ha ho (restrictSpin U₀) v hz w)) (X z w) (Y₁ z w)) :
    ∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M
          (D1.fzTensor M κ (StressTrace.shift (D1.fzTensor M κ 0))) (readFromTests (samples_physical loc h)) o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  exact gap_from_slot_action g Ψ q loc C M o hk encode
    label h a one ha ho block axial stress cyclic (sample_variations (F:=regularFamily Ψ) (q:=q) (M:=M) h cover) T unit mul strong motion
    (fun k => slot_turns (F:=regularFamily Ψ) (q:=q) (M:=M) h cover cov k.val) law U₀ cov scalar vector left right
    v ξ hξ root hv B₀ base quartic Ω A B I Y E T₀ W J O D₀ P S K fp cut X Y₁ expansion

#print axioms XuGap.Compose.gap_from_slot_action
#print axioms XuGap.Compose.gap_from_covered_action
end XuGap
