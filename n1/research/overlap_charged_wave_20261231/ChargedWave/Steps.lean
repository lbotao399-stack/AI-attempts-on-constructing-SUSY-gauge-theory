import ChargedWave.Modes

/-! The real charged block after removing the common cubic scale. The two products give the exact forward columns in the registered basis. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

structure Step where
  diag : ℝ
  mix : ℝ

def Step.even (S : Step) := S.diag + S.mix
def Step.odd (S : Step) := S.diag - S.mix

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def Step.act (s : Step) (z : V × V) : V × V :=
  ((s.diag:ℂ) • z.1 + (s.mix:ℂ) • z.2, (s.mix:ℂ) • z.1 + (s.diag:ℂ) • z.2)

theorem plus_step (s : Step) (z : V × V) :
    (s.act z).1 + (s.act z).2 = (s.even:ℂ) • (z.1 + z.2) := by
  simp only [Step.act, Step.even, Complex.ofReal_add, add_smul, smul_add]
  abel

theorem minus_step (s : Step) (z : V × V) :
    (s.act z).1 - (s.act z).2 = (s.odd:ℂ) • (z.1 - z.2) := by
  simp only [Step.act, Step.odd, Complex.ofReal_sub, sub_smul, smul_sub]
  abel

def carried (s : ℕ → Step) (v w : V) : ℕ → V × V
  | 0 => (v,w)
  | m+1 => (s m).act (carried s v w m)

def weight (s : ℕ → Step) (m : ℕ) (f : Step → ℝ) : ℝ := ∏ j ∈ Finset.range m, f (s j)

theorem plus_prod (s : ℕ → Step) (v w : V) (m : ℕ) :
    (carried s v w m).1 + (carried s v w m).2 = evenMode (weight s m Step.even) v w := by
  induction m with
  | zero => simp [carried, weight, evenMode]
  | succ m h =>
    rw [carried, plus_step, h]
    simp only [evenMode, weight, Finset.prod_range_succ, Complex.ofReal_mul, smul_smul]
    rw [mul_comm]

theorem minus_prod (s : ℕ → Step) (v w : V) (m : ℕ) :
    (carried s v w m).1 - (carried s v w m).2 = oddMode (weight s m Step.odd) v w := by
  induction m with
  | zero => simp [carried, weight, oddMode]
  | succ m h =>
    rw [carried, minus_step, h]
    simp only [oddMode, weight, Finset.prod_range_succ, Complex.ofReal_mul, smul_smul]
    rw [mul_comm]

end ChargedWave

#print axioms ChargedWave.plus_step
#print axioms ChargedWave.minus_step
#print axioms ChargedWave.plus_prod
#print axioms ChargedWave.minus_prod
