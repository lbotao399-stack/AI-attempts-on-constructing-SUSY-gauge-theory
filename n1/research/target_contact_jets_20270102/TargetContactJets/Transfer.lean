import TargetContactJets.Incident

/-! Only the children occurring in a given row have to be smooth. The equality before Taylor subtraction is needed as a germ on just the ray being tested. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
def Smooth (r : Row d) (W : Functions d) :=
  ∀ j, ContDiff ℝ ∞ (W (r.terms j).child)

theorem row_smooth (r : Row d) (W : Functions d) (s : Smooth r W) :
    ContDiff ℝ ∞ (raw r W) :=
  ContDiff.sum fun j _ => (term_transfer _ W (s j) r.budget).1

theorem transfer (r : Row d) (W : Functions d) (s : Smooth r W)
    (p : Chart (4*r.inputs))
    (h : ∀ᶠ t : ℝ in 𝓝 0, raw r W (t • p) = r.rhs (t • p)) :
    value r (read W) p = r.rhs p := by
  have b := numerical_value r.small
  have v := jet_congr r.budget (row_smooth r W s) b.1 p h
  rw [b.2] at v
  unfold raw at v
  rw [jet_sum r.budget _ (fun j => rawTerm (r.terms j) W)
    (fun j _ => (term_transfer _ W (s j) r.budget).1)] at v
  exact (Finset.sum_congr rfl fun j _ =>
    ((term_transfer (r.terms j) W (s j) r.budget).2 p).symm).trans v

theorem no_single_cut (u : Data d) (h : NoSingleton u) (i : ι) (z : d i = 0)
    (k : ℤ) (p : Chart (4*d i)) : cut u i k p = 0 := by
  unfold cut through block
  exact Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun a _ => by rw [h ⟨i,j,a⟩ z,mul_zero]

end
end TargetContactJets

#print axioms TargetContactJets.Smooth
#print axioms TargetContactJets.row_smooth
#print axioms TargetContactJets.transfer
#print axioms TargetContactJets.no_single_cut
