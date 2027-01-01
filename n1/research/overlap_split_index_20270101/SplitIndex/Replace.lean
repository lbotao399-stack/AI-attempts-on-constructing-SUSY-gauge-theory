import SplitIndex.Empty

/-! Change just one shift, with explicit tests on the new forward commutators. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {I : Type} [Fintype I] [DecidableEq I]

structure Valid (W : WilsonFrame I) (A : Matrix I I ℂ) : Prop where
  left : star A * A = 1
  right : A * star A = 1
  spin (i : Fin 4) : Commute (W.gamma i) A
  chir : Commute W.chir A

variable {W : WilsonFrame I} {A B : Matrix I I ℂ}

theorem valid_one (W : WilsonFrame I) : Valid W 1 :=
  ⟨by simp,by simp,fun _ => Commute.one_right _,Commute.one_right _⟩

theorem Valid.mul (a : Valid W A) (b : Valid W B) : Valid W (A*B) := by
  refine ⟨?_,?_,fun i => (a.spin i).mul_right (b.spin i),a.chir.mul_right b.chir⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star A), a.left, one_mul,b.left]
  · rw [star_mul, mul_assoc, ← mul_assoc B, b.right,one_mul,a.right]

theorem Valid.neg (a : Valid W A) : Valid W (-A) :=
  ⟨by rw [star_neg,neg_mul_neg,a.left],by rw [star_neg,neg_mul_neg,a.right],
    fun i => (a.spin i).neg_right,a.chir.neg_right⟩

theorem valid_shift (W : WilsonFrame I) (i : Fin 4) : Valid W (W.T i) :=
  ⟨W.shiftL i,W.shiftR i,fun j => W.spins j i,W.signs i⟩

def place (W : WilsonFrame I) (μ : Fin 4) (A : Matrix I I ℂ)
    (a : Valid W A) : WilsonFrame I where
  T j := if j = μ then A else W.T j
  gamma := W.gamma
  chir := W.chir
  shiftL i := by split <;> [exact a.left; exact W.shiftL i]
  shiftR i := by split <;> [exact a.right; exact W.shiftR i]
  gammaSA := W.gammaSA
  gammaSq := W.gammaSq
  cliff := W.cliff
  spins i j := by split <;> [exact a.spin i; exact W.spins i j]
  chirSA := W.chirSA
  chirSq := W.chirSq
  graded := W.graded
  signs i := by split <;> [exact a.chir;exact W.signs i]

theorem flip_switch {r : ℝ} (e : Switch A B r) : Switch B A r := by
  unfold Switch
  rw [norm_sub_rev]
  exact e

theorem place_tight (w : Tight W) (μ : Fin 4) (a : Valid W A)
    (e : ∀ j, μ ≠ j → Switch A (W.T j) (1/48)) : Tight (place W μ A a) := by
  intro i j h
  by_cases q : i = μ
  · subst i
    simpa only [place,if_pos rfl,if_neg h.ne.symm] using e j h.ne
  by_cases r : j = μ
  · subst j
    simpa only [place,if_pos rfl,if_neg q] using flip_switch (e i h.ne.symm)
  simpa only [place,if_neg q,if_neg r] using w i j h

end SplitIndex

#print axioms SplitIndex.valid_one
#print axioms SplitIndex.Valid.mul
#print axioms SplitIndex.Valid.neg
#print axioms SplitIndex.valid_shift
#print axioms SplitIndex.flip_switch
#print axioms SplitIndex.place_tight
