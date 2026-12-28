import PhysicalMatch
import FourWeights
import SixProducts

/-!
# All single-field inputs to the ordered-product estimate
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

theorem site_data (same : q.physical = Z.fields.susy) (t : splitTests C encode)
    (h : A.tensorFields) (law : B.chargeLaw) (cap : CapLift Z.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (unit : C.normalizedUnit one)
    (par : C.HasParity false φ) (val : C.point φ Z.fields.vacuum Z.fields.vacuum = v)
    (spin : spinMatch B T) (invar : ∀ r, A.act r φ = φ)
    (actual : compactFields (F := resolved P) (sameFields same F) (fieldRotations A h) encode v ℓ
      (companion p) p.w) :
    siteWeights T (resolved P) p ℓ ∧ sitePowers (resolved P) ℓ := by
  have a := four_powers A (P := resolved P) q same t h law cap scalar k unit par val actual
  exact ⟨resolved_weights A q same t h law cap scalar k unit par val spin invar actual,
    a.1,a.2.2⟩

#print axioms XuGap.EnergyUnits.site_data
end EnergyUnits
end XuGap
