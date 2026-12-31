import ChargeLimit.BornIntegral
import ChargeLimit.CubeLabels
import ChargeLimit.FreeBump

/-! Reflected free pairing on the 24 independent field labels.
The minus in raw fixes the relative ordering of the spin indices
when the spectral point is first and x is second minus first. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

def label (a : Cube.Input) : Paper.Field :=
  .strength a.1.val.1 a.1.val.2 a.2

def clock (d : Cube.Pair) : ℂ := timeFactor (label (d,0))

lemma clock_eq (d : Cube.Pair) (α : Fin 4) : timeFactor (label (d,α)) = clock d := rfl
lemma clock_ne (d : Cube.Pair) : clock d ≠ 0 := LatticeWard.time_ne _

def raw (x : Space) (d e : Cube.Pair) (c b : Fin 4) :=
  -Born.tensor x e.val.1 e.val.2 d.val.1 d.val.2 *
    (Born.spinLine x * chargeConj) b c

lemma convention (x : Space) (d e : Cube.Pair) (β : Fin 4) :
    raw x d e 1 β = -Born.freePair x d.val.1 d.val.2 (label (e,β)) := by
  rw [raw,label,Born.freePair,neg_mul]

def gram (x : Space) (a b : Cube.Input) :=
  ∑ c : Fin 4, conjugation (label a) (label (a.1,c)) *
    (raw x a.1 b.1 c b.2 / (clock a.1 * clock b.1))

lemma cc : chargeConj * chargeConj = -(1:Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chargeConj,Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

lemma contract (D : Mat) (α β : Fin 4) :
    ∑ c, (D * chargeConj) β c * (chargeConj * gamma 3) c α = -(D * gamma 3) β α := by
  rw [← Matrix.mul_apply,← Matrix.mul_assoc,Matrix.mul_assoc D,cc,
    Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,Matrix.neg_apply]

lemma gram_eq (x : Space) (a b : Cube.Input) :
    gram x a b =
      -Born.tensor x b.1.val.1 b.1.val.2 a.1.val.1 a.1.val.2 /
        (clock a.1 * clock b.1) * (Born.spinLine x * gamma 3) b.2 a.2 := by
  have hh := contract (Born.spinLine x) a.2 b.2
  have h' := congrArg Neg.neg hh
  rw [neg_neg] at h'
  rw [← h',mul_neg,← neg_mul,Finset.mul_sum]
  unfold gram
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [label,conjugation,↓reduceIte,and_self,raw]
  ring

end ChargeLimit.FreeGram
