import MatchWeights

/-!
# All four probe transformations from single-field covariance
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {φ one : V} {v : ℂ} {encode : Hook.S → τ}
    {T : SL2 → H ≃ₗᵢ[ℂ] H} {I : Finset UniformGradient.Chart} {p : Probe I}
    {ℓ : Fin 4 → Λ}

theorem four_weights (same : q.physical = Z.fields.susy) (t : splitTests C encode)
    (h : A.tensorFields) (law : B.chargeLaw) (cap : CapLift Z.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (unit : C.normalizedUnit one)
    (par : C.HasParity false φ) (val : C.point φ Z.fields.vacuum Z.fields.vacuum = v)
    (spin : spinMatch B T) (invar : ∀ r, A.act r φ = φ)
    (actual : compactFields (sameFields same F) (fieldRotations A h) encode v ℓ
      (companion p) p.w) :
    siteWeights T (resolved P) p ℓ := by
  obtain ⟨m₀,m₁,m₂,m₃⟩ := four_matches A q same t h scalar unit actual
  have d := strict_line A law cap scalar k unit par val p.spinor p.w
  refine ⟨weight_from_spin q spin m₀ d.scalar.parity.1 ?_,
    weight_from_spin q spin m₁ d.current.parity.1 ?_,
    weight_from_spin q spin m₂ d.velocity.parity.1 ?_,
    weight_from_spin q spin m₃ d.primitive.parity.1 ?_⟩
  · exact fun e _ r _ => scalar_packet A k unit invar v e r
  · exact fun e he r mat => field_packet A (spin_packets A p he mat).1
  · exact fun e he r mat => field_packet A (spin_packets A p he mat).2.1
  · exact fun e he r mat => field_packet A (spin_packets A p he mat).2.2

theorem resolved_weights (same : q.physical = Z.fields.susy) (t : splitTests C encode)
    (h : A.tensorFields) (law : B.chargeLaw) (cap : CapLift Z.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (unit : C.normalizedUnit one)
    (par : C.HasParity false φ) (val : C.point φ Z.fields.vacuum Z.fields.vacuum = v)
    (spin : spinMatch B T) (invar : ∀ r, A.act r φ = φ)
    (actual : compactFields (F := resolved P) (sameFields same F) (fieldRotations A h) encode v ℓ
      (companion p) p.w) :
    siteWeights T (resolved P) p ℓ := by
  have k₀ := four_weights A (P := resolved P) q same t h law cap scalar k unit par val
    spin invar actual
  have a {j : ℝ} {l : Λ}
      (r : spinWeight T (rayAxis p.spinor) j ((resolved (resolved P)).point l)) :
      spinWeight T (rayAxis p.spinor) j ((resolved P).point l) := by
    intro e he x y u z hx hy
    have K := r e he x y u z hx hy
    change (P.point l).regular.regular.form x y =
      packetWeight j e * (P.point l).regular.regular.form u z at K
    rw [regular_twice,regular_twice] at K
    exact K
  exact ⟨a k₀.1,a k₀.2.1,a k₀.2.2.1,a k₀.2.2.2⟩

#print axioms XuGap.EnergyUnits.four_weights
#print axioms XuGap.EnergyUnits.resolved_weights
end EnergyUnits
end XuGap
