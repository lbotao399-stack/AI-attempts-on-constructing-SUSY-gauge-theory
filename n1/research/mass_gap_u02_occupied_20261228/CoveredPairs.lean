import XuGap.PairedWeight

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Second paired factors without a second gauge weight

Every fixed Fock bra has a continuous representative on actual
support. Multiplying a weighted coefficient by a second coefficient
therefore stays in the span with one original denominator.
-/

open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
variable (r : XuGap.ActualU1FiniteRegulator)

theorem covered_word {k : ℕ} (f : Fin k → Test r.slots) :
    Covered r (fun U => original U (blade f)) := by
  let A := fun U : r.gaugeConfig => orderedMatrix (majoranaExtension U masslessTuning)
  let F := fun _ : r.gaugeConfig => fun (j : Fin k) i => f j ((slotOrder r.geometry.n).symm i)
  have h : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp
      ((continuous_apply _).comp (majoranaExtension_continuous masslessTuning))
  refine ⟨_,orderedWord_continuous _ _ A F h continuous_const,?_⟩
  intro U t
  simp only [original,field_read,fieldWord,A,F,majoranaExtension_eq_actual r.beta masslessTuning U
    (actual_slack_admitted r.beta U t)]

theorem covered_tail (a : Bra r.slots) (l : List (Test r.slots)) :
    Covered r (fun U => original U (a * letters l)) := by
  induction a using CliffordAlgebra.right_induction generalizing l with
  | algebraMap c =>
    have h := covered_word r l.get
    rw [← letters_blade,List.ofFn_get] at h
    simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
    exact covered_product r (fun _ => c) _ (continuous_covered _ continuous_const) h
  | add a b ih jh =>
    obtain ⟨f,h,p⟩ := ih l
    obtain ⟨g,t,q⟩ := jh l
    exact ⟨fun U => f U + g U,h.add t,
      fun U e => by simp only [add_mul,map_add,p U e,q U e]⟩
  | mul_ι u a ih =>
    change Covered r (fun U => original U (a * gen u * letters l))
    simp only [mul_assoc,← letters_cons]
    exact ih (u::l)

theorem covered_pair (a : List (Line r.geometry.n)) :
    Covered r (fun U => (pairedValue U a : ℂ)) := by
  obtain ⟨f,t,e⟩ := covered_tail r (pairedBra a) []
  refine ⟨f,t,fun U h => ?_⟩
  simp only [value_cast r.geometry.even h,← e U h]
  change original U (pairedBra a) = original U (pairedBra a * 1)
  rw [mul_one]

theorem pair_product_sum (a b : List (Line r.geometry.n)) :
    RawSum r (fun U => ((pairWeight r a U * pairedValue U b : ℝ) : ℂ)) := by
  simp only [Complex.ofReal_mul,mul_comm (pairWeight r a _ : ℂ)]
  exact (pair_sum r a).multiply _ (covered_pair r b)

#print axioms XuGap.OriginalMeasure.Occupied.covered_word
#print axioms XuGap.OriginalMeasure.Occupied.covered_tail
#print axioms XuGap.OriginalMeasure.Occupied.covered_pair
#print axioms XuGap.OriginalMeasure.Occupied.pair_product_sum

end XuGap.OriginalMeasure.Occupied
