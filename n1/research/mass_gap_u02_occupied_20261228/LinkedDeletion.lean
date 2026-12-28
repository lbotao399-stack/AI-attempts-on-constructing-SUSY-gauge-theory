import XuGap.Occurrences
import XuGap.LocalKernels

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Signed deletions indexed by actual occurrences

Labels are fixed before evaluating the rows at the links. Thus
repeated, vanishing and link-dependent rows have the same index
set in every term of the integral.
-/

variable {r : XuGap.ActualU1FiniteRegulator}

theorem left_links (l : List (SourceRow r)) (U : r.gaugeConfig) (z : Test r.slots) :
    leftErase z (letters (atLinks l U)) =
      ∑ i : Fin l.length, ((-1:ℂ)^i.val * (z ⬝ᵥ l.get i U)) •
        letters (atLinks (l.eraseIdx i.val) U) := by
  induction l with
  | nil => simp [atLinks,letters,leftErase_empty]
  | cons u l ih =>
    rw [links_cons,letters_cons,leftErase_step,ih,Finset.mul_sum]
    erw [Fin.sum_univ_succ (n := l.length)]
    simp only [Fin.val_zero,pow_zero,List.get_cons_zero,one_mul,List.eraseIdx_zero,
      Fin.val_succ,List.get_cons_succ',List.tail_cons,List.eraseIdx_cons_succ,links_cons,
      letters_cons,pow_succ,mul_neg_one,neg_mul,neg_smul,Algebra.mul_smul_comm,
      sum_neg_distrib,sub_eq_add_neg]

def cutFactor (z : SourceRow r) (l : List (SourceRow r)) (i : Fin l.length)
    (c : r.gaugeConfig → ℂ) (U : r.gaugeConfig) :=
  c U * ((-1:ℂ)^i.val * (z U ⬝ᵥ l.get i U))

def cutIntegrand (W : Family r) (z : SourceRow r) (l : List (SourceRow r)) (i : Fin l.length)
    (c : r.gaugeConfig → ℂ) (U : r.gaugeConfig) :=
  cutFactor z l i c U * density r W (request (l.eraseIdx i.val)) U

def OnSupport (W : Family r) (u z : SourceRow r) : Prop :=
  ∀ U, gaugeDensity r.beta U ≠ 0 → Deletes (W U) (u U) (z U)

theorem cut_factor {c : r.gaugeConfig → ℂ} {z : SourceRow r} (t : Covered r c)
    (h : Covered r z) {l : List (SourceRow r)} (d : ∀ f ∈ l, Covered r f) (i : Fin l.length) :
    Covered r (cutFactor z l i c) :=
  covered_product _ _ _ t (covered_product _ _ _ (continuous_covered _ continuous_const)
    (covered_dot _ (d _ (List.get_mem l i)) h))

theorem delete_links {W : Family r} {u z : SourceRow r}
    (h : OnSupport W u z) (l : List (SourceRow r)) (c : r.gaugeConfig → ℂ)
    (U : r.gaugeConfig) :
    c U * density r (weighted r W) (request (u::l)) U =
      ∑ i : Fin l.length, cutIntegrand (weighted r W) z l i c U := by
  simp only [cutIntegrand,cutFactor,density_letters,weighted_apply,links_cons,letters_cons]
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [scalarWeight,ha]
  rw [(h U ha).prepend,left_links,map_sum,Finset.mul_sum,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul]; ring

#print axioms XuGap.OriginalMeasure.Occupied.left_links
#print axioms XuGap.OriginalMeasure.Occupied.cut_factor
#print axioms XuGap.OriginalMeasure.Occupied.delete_links

end XuGap.OriginalMeasure.Occupied
