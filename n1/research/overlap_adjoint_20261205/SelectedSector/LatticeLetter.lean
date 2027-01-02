import SelectedSector.CompoundRead
import SelectedSector.FiniteTail

/-! One finite alphabet per regulator. A term is fixed by a label
before the smear, the word, the clocks and the scalar bound are
chosen. Each elementary fermion row uses the physical spacing.
The list degree implements the original parity. -/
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


structure Insertion (r : FixedRegulator) (p : Bool) where
  coefficient : SpaceTest →ₗ[ℂ] C(r.gaugeConfig, ℂ)
  tests : List C(r.gaugeConfig, r.slots → ℂ)
  degree : tests.length % 2 = p.toNat

def physicalRow (r : FixedRegulator) (a : C(r.gaugeConfig, r.slots → ℂ)) :
    C(r.gaugeConfig, r.slots → ℂ) :=
  ⟨fun U => r.physicalFieldRow (a U), continuous_pi fun i =>
    continuous_const.mul ((continuous_apply i).comp a.continuous)⟩

def Insertion.smear {p} (a : Insertion r p) (f : SpaceTest) : Monomial r :=
  ⟨a.coefficient f,a.tests.map (physicalRow r)⟩

theorem Insertion.parity {p} (a : Insertion r p) (f : SpaceTest) :
    (a.smear f).fields.length % 2 = p.toNat := by
  rw [smear,List.length_map]
  exact a.degree

structure Alphabet (F : ContinuumFields S.resolution ι) (s : ActualU1ResidualStage) where
  terms : ∀ i, List (Insertion s.reference (F.parity i))

variable (A : Alphabet F s)

def Alphabet.letter (u : ActualGroundAtom F) : Compound s.reference :=
  (A.terms u.i).map fun a => a.smear u.f

def Alphabet.expand : List (ActualGroundAtom F) → Compound s.reference
  | [] => [Monomial.unit s.reference]
  | u :: v => combine (A.letter u) (Alphabet.expand v)

theorem Alphabet.append (u v : List (ActualGroundAtom F)) :
    A.expand (u++v) = combine (A.expand u) (A.expand v) := by
  induction u with
  | nil => exact (combine_unit _).1.symm
  | cons a u h => rw [List.cons_append,expand,h,expand,combine_assoc]

def Alphabet.read (u : List (ActualGroundAtom F)) := compoundRead s (A.expand u)

theorem Alphabet.empty : A.read [] = 1 := by
  simp [read,expand,compoundRead,Monomial.empty]

theorem Alphabet.lift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Ω → s.reference.gaugeConfig} (hl : Measurable l)
    (hp : Measure.map l μ = linkMeasure s.reference.geometry.n) (u : List (ActualGroundAtom F)) :
    Integrable (fun ω => compoundAt s (A.expand u) (l ω)) μ ∧
      (∫ ω, compoundAt s (A.expand u) (l ω) ∂μ) = A.read u :=
  compound_lift hl hp _

#print axioms XuGap.SelectedSector.Insertion
#print axioms XuGap.SelectedSector.physicalRow
#print axioms XuGap.SelectedSector.Insertion.smear
#print axioms XuGap.SelectedSector.Insertion.parity
#print axioms XuGap.SelectedSector.Alphabet
#print axioms XuGap.SelectedSector.Alphabet.letter
#print axioms XuGap.SelectedSector.Alphabet.expand
#print axioms XuGap.SelectedSector.Alphabet.append
#print axioms XuGap.SelectedSector.Alphabet.read
#print axioms XuGap.SelectedSector.Alphabet.empty
#print axioms XuGap.SelectedSector.Alphabet.lift
end XuGap.SelectedSector
