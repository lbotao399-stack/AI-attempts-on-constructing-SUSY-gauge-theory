import XuGap.WardDivergence
import XuGap.WardLinks
import XuGap.PartitionPositive

/-!
# Identification with the original normalized occupied measurement
-/

noncomputable section
open MeasureTheory
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable (r : XuGap.ActualU1FiniteRegulator) {I : Type}
    {R : LinkRotation r.geometry.n}

theorem covered_row_along {u : SourceRow r}
    (hu : ∀ U, WilsonOpen U → regularRow R.flow U u) :
    Covered r u :=
  covered_along r R (fun U h => along_pi (hu U h))

theorem covered_row_dot {u : SourceRow r}
    (hu : ∀ U, WilsonOpen U → regularRow R.flow U u) :
    Covered r (fun U i => velocity R.flow (fun V => u V i) U) :=
  covered_wilson r (fun U h => continuousAt_pi.mpr fun i => (hu U h i).2.1)

def linkSources (s : External r.geometry.n I) (h : s.Smooth R) : Sources r I where
  f := s.f
  v := s.v
  n := s.b
  hf := fun i => covered_row_along r (R := R) (fun U hu => (h U hu).1 i)
  hv := fun i => covered_row_along r (R := R) (fun U hu => (h U hu).2.1 i)
  hn := fun i j => covered_along r R (fun U hu => (h U hu).2.2 i j)
  skew := s.skew

theorem normalized_state (U : r.gaugeConfig) (a : Bra r.slots) :
    state r U a =
      centeredValue r.beta masslessTuning U a / XuGap.actualU1VacuumDenominator r := by
  rw [state,phi_source,weighted_apply,scalarWeight,div_mul_eq_mul_div]
  rfl

variable (s : External r.geometry.n I) (h : s.Smooth R) (l : List I)

theorem normalized_source (x : Word r) (U : r.gaugeConfig) :
    (linkSources r s h).reading x (fun _ => 1) l U =
      centeredValue r.beta masslessTuning U (s.value l x U) /
        XuGap.actualU1VacuumDenominator r := by
  rw [Sources.reading,one_mul,normalized_state]
  rfl

def normalizedLink (R : LinkRotation r.geometry.n) (x dx : Word r)
    (U : r.gaugeConfig) : ℂ :=
  s.divergence R r.beta masslessTuning l x dx U / XuGap.actualU1VacuumDenominator r

variable {x dx : Word r}

theorem measured_link_derivative (hx : Carried R x dx) (U : r.gaugeConfig) :
    HasDerivAt (fun t =>
      (linkSources r s h).reading x (fun _ => 1) l (R.flow.move t U))
      (normalizedLink r s l R x dx U) 0 := by
  simp only [normalized_source,normalizedLink,s.divergence_eq]
  exact ((s.carried h hx l).derivative r.beta masslessTuning U).div_const _

include h in
theorem normalized_link_ward (hx : Carried R x dx) :
    XuGap.actualU1VacuumDenominator r ≠ 0 ∧
    Integrable (normalizedLink r s l R x dx) (linkMeasure r.geometry.n) ∧
    (∫ U, normalizedLink r s l R x dx U ∂linkMeasure r.geometry.n) = 0 := by
  refine ⟨actual_partition_ne_zero r,?_,?_⟩
  · exact (s.divergence_integrable r.beta masslessTuning l h hx).div_const _
  · simp only [normalizedLink,integral_div,s.link_ward r.beta masslessTuning l h hx,zero_div]

#print axioms XuGap.Measured.covered_row_along
#print axioms XuGap.Measured.covered_row_dot
#print axioms XuGap.Measured.linkSources
#print axioms XuGap.Measured.normalized_state
#print axioms XuGap.Measured.normalized_source
#print axioms XuGap.Measured.normalizedLink
#print axioms XuGap.Measured.measured_link_derivative
#print axioms XuGap.Measured.normalized_link_ward

end XuGap.Measured
