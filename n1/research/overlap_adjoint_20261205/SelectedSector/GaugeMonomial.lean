import SeaStage

/-! One ordered term of a source. A bosonic factor is retained even
for the empty fermion list. All rows can depend on the same links.
Only the gauge-weighted coefficient needs continuity at the wall. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}

structure Monomial (r : FixedRegulator) where
  factor : C(r.gaugeConfig, ℂ)
  fields : List C(r.gaugeConfig, r.slots → ℂ)

def Monomial.unit (r : FixedRegulator) : Monomial r := ⟨1,[]⟩

def Monomial.join (a b : Monomial r) : Monomial r := ⟨a.factor*b.factor,a.fields++b.fields⟩

theorem Monomial.join_assoc (a b d : Monomial r) :
    (a.join b).join d = a.join (b.join d) := by
  simp only [Monomial.join,mul_assoc,List.append_assoc]

theorem Monomial.join_unit (a : Monomial r) : a.join (unit r) = a ∧ (unit r).join a = a := by
  simp [Monomial.join,Monomial.unit]

def Monomial.rows (a : Monomial r) (U : r.gaugeConfig)
    (i : Fin a.fields.length) : r.slots → ℂ := a.fields.get i U

theorem Monomial.rows_continuous (a : Monomial r) : Continuous a.rows :=
  continuous_pi fun i => (a.fields.get i).continuous

def Monomial.integrand (s : ActualU1ResidualStage) (a : Monomial s.reference)
    (U : s.reference.gaugeConfig) : ℂ :=
  a.factor U * ((gaugeDensity s.reference.beta U : ℂ) *
    fieldWord U s.mass a.fields.length (a.rows U))

theorem Monomial.continuous (a : Monomial s.reference) : Continuous (integrand s a) :=
  a.factor.continuous.mul (actual_weighted_word_continuous s.reference.beta s.mass
    _ a.rows a.rows_continuous (actual_slack_admitted _))

theorem Monomial.integrable (a : Monomial s.reference) :
    Integrable (integrand s a) (linkMeasure s.reference.geometry.n) := by
  letI : IsProbabilityMeasure (linkMeasure s.reference.geometry.n) := by
    unfold linkMeasure
    infer_instance
  exact (continuous a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def Monomial.read (s : ActualU1ResidualStage) (a : Monomial s.reference) : ℂ :=
  (∫ U, integrand s a U ∂linkMeasure s.reference.geometry.n) / s.Z

theorem Monomial.one (a : Monomial s.reference) (e : a.factor = 1) :
    read s a = s.read a.fields.length a.rows := by
  simp only [read,integrand,e,ContinuousMap.one_apply,one_mul]
  rfl

theorem Monomial.empty (s : ActualU1ResidualStage) : read s (unit s.reference) = 1 := by
  rw [one _ rfl]
  have e : (unit s.reference).rows =
      (fun _ j => Fin.elim0 j : s.reference.gaugeConfig → Fin 0 → s.reference.slots → ℂ) := by
    funext U j
    exact Fin.elim0 j
  rw [e]
  exact stage_normalized s

#print axioms XuGap.SelectedSector.Monomial
#print axioms XuGap.SelectedSector.Monomial.unit
#print axioms XuGap.SelectedSector.Monomial.join
#print axioms XuGap.SelectedSector.Monomial.join_assoc
#print axioms XuGap.SelectedSector.Monomial.join_unit
#print axioms XuGap.SelectedSector.Monomial.rows
#print axioms XuGap.SelectedSector.Monomial.rows_continuous
#print axioms XuGap.SelectedSector.Monomial.integrand
#print axioms XuGap.SelectedSector.Monomial.continuous
#print axioms XuGap.SelectedSector.Monomial.integrable
#print axioms XuGap.SelectedSector.Monomial.read
#print axioms XuGap.SelectedSector.Monomial.one
#print axioms XuGap.SelectedSector.Monomial.empty
end XuGap.SelectedSector
