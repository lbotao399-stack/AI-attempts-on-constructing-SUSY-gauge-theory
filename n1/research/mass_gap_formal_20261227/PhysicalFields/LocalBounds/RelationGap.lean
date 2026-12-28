import LocalBounds.ModeGap
import LocalBounds.RelationLines
/-! The conditional mass gap with the scalar local relation on the
original multiplet. Charge covariance is recovered from compact
test measurements in the second entry point. -/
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

theorem Compose.gap_from_local_relation (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (regularFamily Ψ).Local g q.positive hookTests)
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (label : Bool → V → Λ) (h : sampleLabels (F:=regularFamily Ψ) M encode label)
    (a one : V) (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (stress : sampleStressLaw ((regularFamily Ψ).build g q.positive hookTests loc) M encode κ)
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
    (v : ℂ) (pos : v ≠ 0)
    (hv : ((regularFamily Ψ).point (label false a)).form s.Ω s.Ω = v)
    (B₀ : BoostCover.Tensor 4 0 →ₗ[ℂ] V)
    (base : B₀ (fourDotted (1,0)) = M.Bstar)
    (quartic : ∀ r z, U₀ r (B₀ (fourDotted z)) = B₀ (fourDotted (dottedImage r z)))
    (stat : slotStatistics M encode U₀) (c : chargeColumns M U₀)
    (poly : tensorOrbits U₀)
    (identity : ∀ f p, ∃ r : ℂ, M.smear f p one = r • 1)
    (lines : relationLines (F:=regularFamily Ψ) (q:=q) M U₀ label a one v
      (spin_action_rotations vector c.1 c.2)) :
    ∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M
          (D1.fzTensor M κ (StressTrace.shift (D1.fzTensor M κ 0))) (readFromTests (samples_physical loc h)) o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  exact gap_from_modes g Ψ q loc M o hk encode label h a one ha ho stress cyclic cover
    T unit mul strong motion law U₀ cov scalar vector v pos hv B₀ base quartic
    stat c poly identity ((relation_modes_iff (F:=regularFamily Ψ) (q:=q) (M:=M)
      (label:=label) (a:=a) (one:=one) (v:=v) (rot:=spin_action_rotations vector c.1 c.2)
      poly c).mp lines)

theorem Compose.gap_from_compact_local_relation (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : (regularFamily Ψ).Local g q.positive hookTests)
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (encode : Hook.S → τ)
    (label : Bool → V → Λ) (h : sampleLabels (F:=regularFamily Ψ) M encode label)
    (a one : V) (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (stress : sampleStressLaw ((regularFamily Ψ).build g q.positive hookTests loc) M encode κ)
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
    (v : ℂ) (pos : v ≠ 0)
    (hv : ((regularFamily Ψ).point (label false a)).form s.Ω s.Ω = v)
    (B₀ : BoostCover.Tensor 4 0 →ₗ[ℂ] V)
    (base : B₀ (fourDotted (1,0)) = M.Bstar)
    (quartic : ∀ r z, U₀ r (B₀ (fourDotted z)) = B₀ (fourDotted (dottedImage r z)))
    (center : ∀ y : U, T spinCenter y = (regularFamily Ψ).grade.Γ y)
    (sep : compactKernel M encode = ⊥)
    (poly : tensorOrbits U₀)
    (fixed : U₀ spinCenter one = one)
    (lines : ∀ rot : pointRotations M (restrictSpin U₀),
      relationLines (F:=regularFamily Ψ) (q:=q) M U₀ label a one v rot) :
    ∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M
          (D1.fzTensor M κ (StressTrace.shift (D1.fzTensor M κ 0))) (readFromTests (samples_physical loc h)) o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport (physicalMeasure m), z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  exact gap_from_compact_modes g Ψ q loc M o hk encode label h a one ha ho stress cyclic cover
    T unit mul strong motion law U₀ cov scalar vector v pos hv B₀ base quartic
    center sep poly fixed (fun rot => (relation_modes_iff (F:=regularFamily Ψ) (q:=q)
      (M:=M) (label:=label) (a:=a) (one:=one) (v:=v) (rot:=rot) poly
      (separated_charges (F:=regularFamily Ψ) (q:=q) h cov law unit mul strong motion sep)).mp
        (lines rot))

#print axioms XuGap.Compose.gap_from_local_relation
#print axioms XuGap.Compose.gap_from_compact_local_relation
end XuGap
