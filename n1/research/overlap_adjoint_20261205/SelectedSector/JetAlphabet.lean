import SelectedSector.JetSmear
import SelectedSector.ScheduledWords

/-! At each cutoff the coefficients form a single linear table.
Gauge-invariant combinations and quantitative restrictions on that
table must be supplied by the renormalization construction. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}
open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H]
variable {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] {D₀ : Variations S V₀}
    {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    (R : Primary D₀ W L J) [Countable J]
variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    (A : Schedule p c) (B : ∀ d t, Alphabet R.fields (A.stage d t))

def Jet.expand {p : Bool} (r : FixedRegulator) (a : Jet p →₀ ℂ) :
    List (Insertion r p) :=
  a.support.toList.flatMap fun z => z.block r (a z)

structure Table (W : Type) [AddCommGroup W] [Module ℂ W] where
  entry : ∀ p, W →ₗ[ℂ] (Jet p →₀ ℂ)
  scalar : W →ₗ[ℂ] (SpaceTest →ₗ[ℂ] ℂ)

variable (T : Table W)

def Primary.unadjusted (s : ActualU1ResidualStage) : Alphabet R.fields s where
  terms i := Jet.expand s.reference (T.entry i.1 i.2)

def Primary.polynomial (s : ActualU1ResidualStage) : Alphabet R.fields s :=
  (R.unadjusted T s).adjust (fun i => T.scalar i.2)

theorem Primary.polynomial_one (s : ActualU1ResidualStage) (a : ActualGroundAtom R.fields) :
    (R.polynomial T s).read [a] = if a.i.1 then 0 else T.scalar a.i.2 a.f :=
  (R.unadjusted T s).adjust_read _ _

def Primary.ap (T : D → K → Table W) (d : D) (t : K) :=
  R.polynomial (T d t) (A.stage d t)

def Primary.samples (T : D → K → Table W) := R.lattice A (R.ap A T)

theorem Primary.samples_one (T : D → K → Table W) (d : D) (t : K)
    (a : Insert (Bool × W)) :
    R.samples A T d t [a] = if a.i.1 then 0 else (T d t).scalar a.i.2 a.f :=
  R.polynomial_one _ _ (R.mark a)

#print axioms XuGap.SelectedSector.Jet.expand
#print axioms XuGap.SelectedSector.Table
#print axioms XuGap.SelectedSector.Primary.unadjusted
#print axioms XuGap.SelectedSector.Primary.polynomial
#print axioms XuGap.SelectedSector.Primary.polynomial_one
#print axioms XuGap.SelectedSector.Primary.ap
#print axioms XuGap.SelectedSector.Primary.samples
#print axioms XuGap.SelectedSector.Primary.samples_one
end XuGap.SelectedSector
