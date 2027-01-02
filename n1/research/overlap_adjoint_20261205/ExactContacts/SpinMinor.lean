import ExactContacts.ChiralKernel

/-!
# The order-four determinant for both spins at two points
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Matrix
omit [NeZero n] in
section

variable {D : Op n}

theorem Reachable.opposed (r : Reachable D) (p q : Point n) :
    zeroProjection D (second p) (second q) = zeroProjection D (first q) (first p) := by
  refine tendsto_nhds_unique (r.entry _ _) ((r.entry _ _).congr' (r.mono fun m u => ?_))
  have e := reverse_column u (second p) (first q)
  rw [charge_left,charge_right,neg_inj] at e
  exact congrArg ((m:ℂ) * ·) e.symm

theorem Reachable.vanish' (r : Reachable D) (p : Point n) :
    zeroProjection D (second p) (first p) = 0 := by
  have a := (r.exchange p p).2
  linear_combination a / 2

theorem block_four (a b c d e f : ℂ) :
    (!![a,0,c,d; 0,a,e,f; f,-d,b,0; -e,c,0,b] : Matrix (Fin 4) (Fin 4) ℂ).det =
      (a*b-f*c+d*e)^2 := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := !![a,0,c,d; 0,a,e,f; f,-d,b,0; -e,c,0,b]
  change A.det = _
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,
    show (0 : Fin 4).succAbove 0 = 1 by decide,
    show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide,
    show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide,
    show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide,
    show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide,
    show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide,
    show (3 : Fin 4).succAbove 2 = 2 by decide,
    show (0:Fin 3).succ = 1 by decide,
    show (1:Fin 3).succ = 2 by decide,
    show (2:Fin 3).succ = 3 by decide]
  simp only [show A 0 0 = a by rfl,
    show A 0 1 = 0 by rfl,
    show A 0 2 = c by rfl,
    show A 0 3 = d by rfl,
    show A 1 0 = 0 by rfl,
    show A 1 1 = a by rfl,
    show A 1 2 = e by rfl,
    show A 1 3 = f by rfl,
    show A 2 0 = f by rfl,
    show A 2 1 = -d by rfl,
    show A 2 2 = b by rfl,
    show A 2 3 = 0 by rfl,
    show A 3 0 = -e by rfl,
    show A 3 1 = c by rfl,
    show A 3 2 = 0 by rfl,
    show A 3 3 = b by rfl,
    show (0:Fin 4).val = 0 by rfl,
    show (1:Fin 4).val = 1 by rfl,
    show (2:Fin 4).val = 2 by rfl,
    show (3:Fin 4).val = 3 by rfl]
  ring

def doubleRows (p q : Point n) : Fin 4 → Slot n :=
  ![first p,second p,first q,second q]

theorem Reachable.block (r : Reachable D) (p q : Point n) (t : ℂ) :
    (t • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      (zeroProjection D).submatrix (doubleRows p q) (doubleRows p q)).det =
    (t^2 + t * (zeroProjection D (first p) (first p) +
      zeroProjection D (first q) (first q)) + minor (zeroProjection D) p q)^2 := by
  let A := zeroProjection D
  refine Eq.trans (b := ((t+A (first p) (first p)) * (t+A (first q) (first q)) -
    A (first q) (first p) * A (first p) (first q) +
    A (first p) (second q) * A (second p) (first q))^2) ?_ ?_
  · rw [←block_four]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,doubleRows,Matrix.one_apply,r.opposed,r.vanish,r.vanish',
        (r.exchange q p).1,(r.exchange q p).2]
  · rw [minor,(r.exchange q p).1]
    unfold A
    ring

end

end ExactContacts.Marked
