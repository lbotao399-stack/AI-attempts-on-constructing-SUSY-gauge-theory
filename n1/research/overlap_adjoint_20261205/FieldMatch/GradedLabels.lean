import AxialMatch
import ChargeOrigin
import XuGap.SpinCentral
import LocalBounds.PolyImage

/-!
# Graded compact field labels determine all real variations and rotations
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
    {encode : Hook.S → τ} {T : SL2 → H ≃ₗᵢ[ℂ] H} {h : SL2} {r : L}

/-- The two presentations contain the same graded single-field smears.
An arbitrary label can have several representatives. Neither a matrix
element of an unsmeared field nor a product is part of this comparison. -/
structure GradedLabels (A : SpinMultiplet C B R) (P : PointFamily m Λ)
    (q : Charges g P.grade) (encode : Hook.S → τ) where
  label : Bool → V → Λ
  parity : ∀ p v, P.parity (label p v) = p
  smear : ∀ p v (f : hookTests.compact), (P.read g q.positive hookTests (label p v) f).act =
    F.smear (encode f) p v
  represent : ∀ a, ∃ v, A.act B.central v = Continuum.sign (P.parity a) • v ∧
    ∀ f : hookTests.compact, (P.read g q.positive hookTests a f).act =
      F.smear (encode f) (P.parity a) v
  statistics : ∀ p v, A.act B.central v = Continuum.sign p • v → C.HasParity p v

variable {A q} (D : GradedLabels A P q encode)
include D

theorem GradedLabels.scalar_even {v : V} (a : ∀ r, A.act r v = v) :
    C.HasParity false v := by
  apply D.statistics
  simp [a,Continuum.sign]

theorem GradedLabels.source (t : splitTests C encode) (a : Λ) :
    ∃ v, A.act B.central v = Continuum.sign (P.parity a) • v ∧
      ∀ x y : J.resolution.smooth, ((resolved P).point a).form x y = C.point v x y := by
  obtain ⟨v,hv,h⟩ := D.represent a
  exact ⟨v,hv,full_point q (compact_of_real q t h) (D.statistics _ v hv).1⟩

theorem GradedLabels.output (t : splitTests C encode) {p : Bool} {v : V}
    (hv : SingleParity F p v) (x y : J.resolution.smooth) :
    ((resolved P).point (D.label p v)).form x y = C.point v x y :=
  full_point q (compact_of_real q t (D.smear p v)) hv x y

theorem GradedLabels.variations (same : q.physical = Z.fields.susy)
    (t : splitTests C encode) : rawVariations (resolved P) q := by
  intro a z w
  obtain ⟨v,hv,h⟩ := D.source t a
  have par := (D.statistics _ v hv).1
  refine ⟨D.label (!(P.parity a)) (chargeField F z w v),?_⟩
  intro x y
  rw [D.output t (charge_parity par z w),h,h,charge_origin C par,same]
  rfl

theorem GradedLabels.turns (t : splitTests C encode) (tensor : A.tensorFields)
    (spin : spinMatch B T) (h : SL2) : turnsFamily (resolved P) (T h) := by
  intro a
  obtain ⟨v,hv,f⟩ := D.source t a
  obtain ⟨r,_,act⟩ := spin h
  have hp : A.act B.central (A.act r v) = Continuum.sign (P.parity a) • A.act r v := by
    rw [← A.central_commute tensor,hv,map_smul]
  refine ⟨1,fun _ => D.label (P.parity a) (A.act r v),fun _ => 1,fun _ => D.parity _ _,?_⟩
  intro x y x' y' hx hy
  have i : Z.action.transform r x = x' := Subtype.ext ((act x).symm.trans hx)
  have j : Z.action.transform r y = y' := Subtype.ext ((act y).symm.trans hy)
  rw [Fin.sum_univ_one,one_mul,f,D.output t (D.statistics _ _ hp).1,A.point r v,i,j]

#print axioms XuGap.EnergyUnits.GradedLabels.scalar_even
#print axioms XuGap.EnergyUnits.GradedLabels.source
#print axioms XuGap.EnergyUnits.GradedLabels.output
#print axioms XuGap.EnergyUnits.GradedLabels.variations
#print axioms XuGap.EnergyUnits.GradedLabels.turns
end EnergyUnits
end XuGap
