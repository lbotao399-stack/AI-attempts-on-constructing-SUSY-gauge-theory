import ActiveLaw.Normalized

/-! Realize the entire regular carrier as the original Windows type indexed by the active coordinates. Retrieve exactly its physical column means and symmetrized covariance. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}
open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851
open WindowLog (energy mean linear Inactive)
variable {I R : Type} [Fintype R] (W : Windows I G) (Y : Rows G R)
    {O : ActualPhysicalWindowResidual851.NativeWindowRoster G}
open ActualPhysicalWindowResidual851
open WindowLog (quadratic_sum row_ratio)
variable {w : G → ℝ}

def inherited (s : Finset G) (O : NativeWindowRoster G) : Windows s G where
  loc := ⟨Subtype.val,Subtype.val_injective⟩
  active := s
  patch i := O.patch i
  center i := O.center i
  live i := i.property

theorem column_mean (O : NativeWindowRoster G) (same : ∀ i, O.patch (W.loc i) = W.patch i)
    (i : I) :
    W.mean Y i = mean (fullSelectedGram W Y) O (fullSelectedSource W Y) (W.loc i) := by
  rw [mean,Pi.neg_apply,Matrix.mulVec,dotProduct]
  simp only [Matrix.transpose_apply,← actualSelectedRtildeEntry W Y O same]
  rw [support_sum (W.patch i) _ (by intro k hk; simp [Windows.entry,hk])]
  simp only [Windows.mean,Windows.entry,Windows.source,fullSelectedSource]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dif_pos k.property]

theorem common_column (O : NativeWindowRoster G) :
    (inherited W.active O).cov Y = active W.active (actualSymCovariance (fullSelectedGram W Y) O) ∧
    (inherited W.active O).mean Y =
      fun i : W.active => mean (fullSelectedGram W Y) O (fullSelectedSource W Y) i := by
  refine ⟨actualSelectedCovSubmatrix (inherited W.active O) Y O (fun _ => rfl),?_⟩
  exact funext (fun i => column_mean (inherited W.active O) Y O (fun _ => rfl) i)

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.inherited
#print axioms XuGap.ActiveLaw.column_mean
#print axioms XuGap.ActiveLaw.common_column
