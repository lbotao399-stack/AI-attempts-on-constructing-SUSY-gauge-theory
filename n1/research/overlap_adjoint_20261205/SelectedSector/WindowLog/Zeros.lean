import WindowLog.Split
import WindowLog.Affine
import WindowLog.Trace

/-! Inactive completion in (10.24). The vanishing holds before the trace, u integral, series sum or evaluation on endpoint vectors. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M b q u : ℝ}
open Set
variable {i : G} (p : A.PosDef) (a : ∀ j, A i j = (1 : Matrix G G ℝ) i j)

theorem Split.apply (h : Split A i b) (z : G → ℝ) : (A *ᵥ z) i = b*z i := by
  simp [Matrix.mulVec,dotProduct,fun j => (h j).1,Matrix.one_apply]

def Inactive (A : Matrix G G ℝ) (j : G → ℝ) (O : NativeWindowRoster G)
    (p : A.PosDef) (i : G) : Prop :=
  let C := actualSymCovariance A O
  Split A i 1 ∧ j i = 0 ∧ Split C i 1 ∧ mean A O j i = 0 ∧
  (∀ g, linear g A (mean A O j) j i = 0) ∧ localLog p O i = 0 ∧
  (∀ u, 0 ≤ u → Split (actualDefect A O u) i 0 ∧
    ∀ n : ℕ, Split (actualRtilde A O u * (-actualDefect A O u)^(n+1)) i 0 ∧
      term A O i n u = 0) ∧
  Split (A*C-1) i 0 ∧ ∀ n : ℕ, closedTerm A C i n = 0 ∧
    Split ((-(A*C-1))^(n+1)*A) i 0

include p a in
theorem zeros (O : NativeWindowRoster G) {j : G → ℝ} (hj : j i = 0) :
    Inactive A j O p i := by
  have b := original p a
  have c := split_covariance p a O
  have z : Split (A*actualSymCovariance A O - 1) i 0 := by
    simpa only [mul_one,sub_self] using (b.mul c).sub (split_id i)
  have h : mean A O j i = 0 := by
    have e := split_columns p a O (le_refl 0)
    simp [mean,Matrix.mulVec,dotProduct,fun k => (e k).2,Matrix.one_apply,hj]
  refine ⟨b,hj,c,h,?_,?_,?_,z,?_⟩
  · intro g
    simp only [linear,Pi.smul_apply,Pi.add_apply,b.apply,h,hj,mul_zero,add_zero,smul_zero]
  · exact inactive_log (patch_pos p O i) (patch_row a O i (O.center i))
  · intro v hv
    have w := split_defect p a O hv
    refine ⟨w,fun n => ?_⟩
    have q : Split (-actualDefect A O v) i 0 := by simpa only [neg_zero] using w.neg
    have e := (split_columns p a O hv).mul (q.powers n)
    rw [mul_zero] at e
    exact ⟨e,by rw [term,(e i).1,zero_mul]⟩
  intro n
  have q : Split (-(A*actualSymCovariance A O-1)) i 0 := by simpa only [neg_zero] using z.neg
  exact ⟨by rw [closedTerm,((z.powers n) i).1,zero_mul,mul_zero],
    by simpa only [zero_mul] using (q.powers n).mul b⟩

open Sprint19 ActualSelectedGramWindowBinding851

theorem inactive_rows {I R : Type} [Fintype R] (W : Windows I G) (Y : Rows G R)
    (O : NativeWindowRoster G) (h : (fullSelectedGram W Y).PosDef) (hi : i ∉ W.active) :
    Inactive (fullSelectedGram W Y) (fullSelectedSource W Y) O h i := by
  apply zeros h
  · intro j
    simp [fullSelectedGram,Windows.coeff,hi,Matrix.one_apply]
  simp [fullSelectedSource,Windows.coeff,hi]

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.Split.apply
#print axioms XuGap.WindowLog.Inactive
#print axioms XuGap.WindowLog.zeros
#print axioms XuGap.WindowLog.inactive_rows
