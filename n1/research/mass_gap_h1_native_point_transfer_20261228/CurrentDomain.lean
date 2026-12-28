import D4Bridge.MixedPair
import D4Bridge.GeneratorPair

/-! Adjoints of the measured current and its derivatives on the given common domain. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (F : PointMultiplet S V τ)

def pairedAt (a b : V) : Prop :=
  ∀ f t, CoreAdjoint (F.smear f t a) (F.smear f t b)

theorem paired_derivative (i j : Fin 2) {a b : V} (h : pairedAt F a b) :
    pairedAt F (F.deriv i j a) (F.deriv j i b) := by
  intro f t
  rw [F.hd,F.hd]
  have k := ((momentum_slot S i j).even (h f t)).factor Complex.I
  simp only [Complex.conj_I,neg_smul,smul_neg,neg_neg] at k
  exact k

theorem paired_current (i j : Fin 2) : pairedAt F (F.J i j) (F.J j i) := by
  intro f t
  cases t <;> simp only [F.hJ,Bool.false_eq_true,if_false,if_true]
  · exact (F.fz f).reality i j
  intro x y
  simp

theorem paired_descendant (b k i j : Fin 2) :
    pairedAt F (F.Q b (F.bar k (F.J i j))) (F.bar b (F.Q k (F.J j i))) := by
  intro f t
  cases t <;> simp only [F.hQ,F.hbar,F.hJ,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_false,if_true,map_zero]
  · exact CoreAdjoint.phased_pair (S.adj b) (S.adj_bar k) ((F.fz f).reality i j)
  intro x y
  simp

theorem paired_mixed (x y : SpinSlot) :
    pairedAt F (currentPair F x y) (-currentPair F x.swap y.swap) := by
  rw [reverse_pair,neg_sub]
  intro f t
  rw [currentPair,map_sub,map_sub]
  exact (paired_descendant F y.1 y.2 x.1 x.2 f t).sub
    (paired_derivative F y.1 y.2 (paired_current F x.1 x.2) f t)

#print axioms XuGap.NativeSchwartz.pairedAt
#print axioms XuGap.NativeSchwartz.paired_derivative
#print axioms XuGap.NativeSchwartz.paired_current
#print axioms XuGap.NativeSchwartz.paired_descendant
#print axioms XuGap.NativeSchwartz.paired_mixed
end XuGap.NativeSchwartz
