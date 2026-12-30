import SelectedSector.GaugeRead

/-! Finite expansion before a single Berezin evaluation. Joining
monomials concatenates their rows, even across a contact. No product
of separately normalized expectations occurs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}

abbrev Compound (r : FixedRegulator) := List (Monomial r)

def combine (x y : Compound r) : Compound r :=
  x.flatMap fun a => y.map a.join

theorem combine_unit (x : Compound r) :
    combine [Monomial.unit r] x = x ∧ combine x [Monomial.unit r] = x := by
  have hu : Monomial.join (Monomial.unit r) = id := funext fun a => a.join_unit.2
  refine ⟨by simp [combine,hu],?_⟩
  induction x with
  | nil => rfl
  | cons a w h =>
    change a.join (Monomial.unit r) :: combine w [Monomial.unit r] = a :: w
    rw [h,a.join_unit.1]

theorem combine_assoc (x y z : Compound r) :
    combine (combine x y) z = combine x (combine y z) := by
  simp only [combine,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map]
  simp only [Function.comp_def,← Monomial.join_assoc]

def compoundRead (s : ActualU1ResidualStage) (x : Compound s.reference) : ℂ :=
  (x.map (Monomial.read s)).sum

def compoundAt (s : ActualU1ResidualStage) (x : Compound s.reference)
    (U : s.reference.gaugeConfig) : ℂ :=
  (x.map fun a => Monomial.valueAt s a U).sum

theorem compound_lift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Ω → s.reference.gaugeConfig} (hl : Measurable l)
    (hp : Measure.map l μ = linkMeasure s.reference.geometry.n) (x : Compound s.reference) :
    Integrable (fun ω => compoundAt s x (l ω)) μ ∧
      (∫ ω, compoundAt s x (l ω) ∂μ) = compoundRead s x := by
  induction x with
  | nil => simp [compoundAt,compoundRead]
  | cons a x hx =>
    obtain ⟨hi,he⟩ := a.lift hl hp
    refine ⟨hi.add hx.1,?_⟩
    change (∫ ω, (Monomial.valueAt s a ∘ l) ω + compoundAt s x (l ω) ∂μ) =
      Monomial.read s a + compoundRead s x
    rw [integral_add hi hx.1,hx.2]
    exact congrArg (· + _) he

#print axioms XuGap.SelectedSector.Compound
#print axioms XuGap.SelectedSector.combine
#print axioms XuGap.SelectedSector.combine_unit
#print axioms XuGap.SelectedSector.combine_assoc
#print axioms XuGap.SelectedSector.compoundRead
#print axioms XuGap.SelectedSector.compoundAt
#print axioms XuGap.SelectedSector.compound_lift
end XuGap.SelectedSector
