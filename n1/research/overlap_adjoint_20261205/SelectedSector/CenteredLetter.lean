import SelectedSector.FiniteMean

/-! An even scalar part can be retained for the identity or other
specified vacuum coefficients. With zero scalar part every finite
one-point reading vanishes, including odd fields. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {ι : Type} {F : ContinuumFields S.resolution ι}

def amend (s : ActualU1ResidualStage) (v : SpaceTest →ₗ[ℂ] ℂ) :
    {p : Bool} → List (Insertion s.reference p) → List (Insertion s.reference p)
  | false, a => Insertion.scalar s.reference (v - meanList s a) :: a
  | true, a => a

theorem amend_mean {p} (v : SpaceTest →ₗ[ℂ] ℂ) (a : List (Insertion s.reference p)) :
    meanList s (amend s v a) = if p then 0 else v := by
  cases p with
  | true => exact meanList_odd a
  | false =>
    ext f
    change (Insertion.mean s (Insertion.scalar s.reference (v-meanList s a)) + meanList s a) f = v f
    rw [LinearMap.add_apply]
    change Monomial.read s ((Insertion.scalar s.reference (v-meanList s a)).smear f) + _ = _
    rw [Insertion.scalar_read,LinearMap.sub_apply,sub_add_cancel]

variable (A : Alphabet F s)

def Alphabet.adjust (v : ι → SpaceTest →ₗ[ℂ] ℂ) : Alphabet F s where
  terms i := amend s (v i) (A.terms i)

theorem Alphabet.one (a : ActualGroundAtom F) :
    A.read [a] = meanList s (A.terms a.i) a.f := by
  rw [read,expand,expand,(combine_unit _).2,meanList_apply]
  rfl

theorem Alphabet.adjust_read (v : ι → SpaceTest →ₗ[ℂ] ℂ) (a : ActualGroundAtom F) :
    (A.adjust v).read [a] = if F.parity a.i then 0 else v a.i a.f := by
  rw [one,adjust,amend_mean]
  split <;> rfl

theorem Alphabet.centered (a : ActualGroundAtom F) :
    (A.adjust 0).read [a] = 0 := by
  rw [adjust_read]
  split <;> rfl

#print axioms XuGap.SelectedSector.amend
#print axioms XuGap.SelectedSector.amend_mean
#print axioms XuGap.SelectedSector.Alphabet.adjust
#print axioms XuGap.SelectedSector.Alphabet.one
#print axioms XuGap.SelectedSector.Alphabet.adjust_read
#print axioms XuGap.SelectedSector.Alphabet.centered
end XuGap.SelectedSector
