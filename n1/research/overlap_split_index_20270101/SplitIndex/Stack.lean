import SplitIndex.Diagonal

/-! A diagonal sum of Wilson frames on disjoint children. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
variable (D : P → WilsonFrame I)

def stack : WilsonFrame (P × I) where
  T j := diag (fun p => (D p).T j)
  gamma j := diag (fun p => (D p).gamma j)
  chir := diag (fun p => (D p).chir)
  shiftL i := by
    simp only [diag_star,diag_mul,WilsonFrame.shiftL,diag_one]
  shiftR i := by
    simp only [diag_star,diag_mul,WilsonFrame.shiftR,diag_one]
  gammaSA i := by simp only [diag_star,WilsonFrame.gammaSA]
  gammaSq i := by simp only [diag_mul,WilsonFrame.gammaSq,diag_one]
  cliff i j h := by
    rw [diag_mul,diag_mul,diag_neg]
    exact congrArg diag (funext (fun p => (D p).cliff i j h))
  spins i j := by
    unfold Commute SemiconjBy
    rw [diag_mul,diag_mul]
    exact congrArg diag (funext (fun p => ((D p).spins i j).eq))
  chirSA := by simp only [diag_star,WilsonFrame.chirSA]
  chirSq := by simp only [diag_mul,WilsonFrame.chirSq,diag_one]
  graded i := by
    rw [diag_mul,diag_mul,diag_neg]
    exact congrArg diag (funext (fun p => (D p).graded i))
  signs i := by
    unfold Commute SemiconjBy
    rw [diag_mul,diag_mul]
    exact congrArg diag (funext (fun p => ((D p).signs i).eq))

theorem stack_tight (h : ∀ p, Tight (D p)) : Tight (stack D) := by
  intro i j p
  unfold Switch
  simp only [stack,diag_mul,diag_sub]
  exact diag_bound _ (by norm_num) (fun k => h k i j p)

theorem stack_inc (i : Fin 4) :
    (stack D).inc i = diag (fun p => (D p).inc i) := by
  simp only [stack,WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff,diag_star,
    diag_add,diag_sub,diag_smul,diag_mul]
  rw [← diag_one,diag_sub,diag_add]

theorem stack_h :
    (stack D).H = diag (fun p => (D p).H) := by
  simp only [WilsonFrame.H, WilsonFrame.H0, stack_inc,diag_sum]
  change diag (fun p => (D p).chir) * _ = _
  rw [← diag_one,diag_neg,diag_add,diag_mul]

variable [Nonempty P] [Nonempty I]

theorem stack_index (h : ∀ p, Tight (D p)) :
    signIndex (stack D).H = ∑ p, signIndex (D p).H := by
  have k := covered (stack_tight D h).small
  rw [stack_h] at k ⊢
  exact sum_index _ (fun p => covered (h p).small) k

end SplitIndex

#print axioms SplitIndex.stack_tight
#print axioms SplitIndex.stack_inc
#print axioms SplitIndex.stack_h
#print axioms SplitIndex.stack_index
