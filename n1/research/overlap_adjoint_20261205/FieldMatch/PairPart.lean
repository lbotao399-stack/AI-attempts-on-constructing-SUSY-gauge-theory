import PairVacuum
import ExcitedRelation

/-!
# One operator finite part at all bounded external energies

The family of all continuous dual tests reads the finite part of the
operator-valued angular mean. The chosen primitive is a single odd
point field, independent of the energy cutoff.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ one : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {S : DottedSpin Y Z}
    {G E D W I K : Type} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup W] [Module ℂ W] {P : Separated I E} {Q : Separated K D}
    {M : MovingProbes P (atTop : Filter ℝ)} {N : MovingProbes Q (atTop : Filter ℝ)}
    {R : NeutralRing G E D W} {m₀ : E →ₗ[ℂ] ℂ} {ξ ξP : ℂ}
    {B : PeriodicComparison R M N m₀ ξ ξP}


variable [MeasurableMul₂ G] [MeasurableInv G] [NormedSpace ℝ E] [NormedSpace ℝ D]

    (A : PairFields C φ one S B) (h : PointScalar F φ)
    (k : ScalarIdentity F one) (hn : C.normalizedUnit one) (fp : FinitePart)

theorem PairFields.operator_part {d : ℝ} (hd : 0 ≤ d) :
    let r := (A.data h k hn).reference fp
    fp.HasValue (angular_mean C φ d) (C.full (A.embed (r.Φ.part fp ())) d) := by
  intro r f
  have a := AngularWord.test_part fp r.Φ () (BandTest.both hd f)
  rw [← both_eval C A.embed hd f]
  exact a

theorem PairFields.odd_part :
    SingleParity F true (A.embed ((A.data h k hn).reference fp).v) :=
  A.odd (exact_part B fp).choose

theorem PairFields.full_part {d : ℝ} (hd : 0 ≤ d) :
    let r := (A.data h k hn).reference fp
    C.full (A.embed (r.Φ.part fp ())) d =
      ξ • J.cut d + bandAct (Z₀.spinBandBar d (conj A.z)) true (C.full (A.embed r.v) d) := by
  intro r
  have a : A.embed (r.Φ.part fp ()) - ξ • one = F.rightHook.q A.z (A.embed r.v) := by
    have eq := congrArg A.embed r.scalar
    change A.embed (r.Φ.part fp () - ξ • A.e) = _ at eq
    rwa [map_sub,map_smul,A.unit,A.dotted] at eq
  rw [sub_eq_iff_eq_add'.mp a,map_add,map_smul,Pi.add_apply,Pi.smul_apply,C.unit_band k hn,
    C.polar_bar (A.odd_part h k hn fp) A.z hd]

theorem PairFields.operator_relation {d : ℝ} (hd : 0 ≤ d) :
    let r := (A.data h k hn).reference fp
    fp.HasValue (angular_mean C φ d)
      (ξ • J.cut d + bandAct (Z₀.spinBandBar d (conj A.z)) true (C.full (A.embed r.v) d)) := by
  intro r
  rw [← A.full_part h k hn fp hd]
  exact A.operator_part h k hn fp hd

#print axioms XuGap.EnergyUnits.PairFields.operator_part
#print axioms XuGap.EnergyUnits.PairFields.odd_part
#print axioms XuGap.EnergyUnits.PairFields.full_part
#print axioms XuGap.EnergyUnits.PairFields.operator_relation
end EnergyUnits
end XuGap
