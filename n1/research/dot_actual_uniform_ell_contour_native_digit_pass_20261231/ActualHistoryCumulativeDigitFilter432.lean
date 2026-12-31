import ActualHardTwoDiagonalHistorySymbol432
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Actual finite cumulative line and centered odd box filter
composition. The hard2 map can use the line identity, but the
box identity is used ONLY for odd ordinary widths. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistScaleUp432 (L:ℕ)(p:HistMomentum):HistMomentum:=fun i=>(L:ℂ)*p i

theorem actualHistScaleUpMul432 (A B:ℕ)(p:HistMomentum):
    actualHistScaleUp432 B (actualHistScaleUp432 A p)=
      actualHistScaleUp432 (B*A) p:=by
  funext i
  simp [actualHistScaleUp432,Nat.cast_mul,mul_assoc]

/-- Exact zero-based digit identity, no omitted line phase. -/
theorem actualHistLineMul432 (A B:ℕ)(p:HistMomentum)(i:Fin 4):
    histLine (B*A) p i=
      histLine A p i*histLine B (actualHistScaleUp432 A p) i:=by
  unfold histLine
  calc
    _=∑x:Fin B×Fin A,Complex.exp (Complex.I*(((finProdFinEquiv x).val:ℕ):ℂ)*p i):=
      (finProdFinEquiv.sum_comp _).symm
    _=∑j:Fin B,∑k:Fin A,
      Complex.exp (Complex.I*(k.val:ℂ)*p i)*
      Complex.exp (Complex.I*(j.val:ℂ)*((A:ℂ)*p i)):=by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [←Complex.exp_add]
      congr 1
      simp [finProdFinEquiv_apply_val,Nat.cast_add,Nat.cast_mul]
      ring
    _= _ :=by
      simp only [actualHistScaleUp432,←Finset.sum_mul,←Finset.mul_sum]

/-- Actual centered residue addition requires odd ordinary sides. -/
theorem actualHistOddCenterMul432 (A B:ℕ)(hA:A%2=1)(hB:B%2=1):
    (B*A-1)/2=(A-1)/2+A*((B-1)/2):=by
  have ha:A=2*((A-1)/2)+1:=by omega
  have hb:B=2*((B-1)/2)+1:=by omega
  have hmul:B*A=2*((A-1)/2+A*((B-1)/2))+1:=by
    calc
      B*A=(2*((B-1)/2)+1)*A:=congrArg (fun n=>n*A) hb
      _=2*A*((B-1)/2)+A:=by ring
      _=2*((A-1)/2+A*((B-1)/2))+1:=by nlinarith [ha]
  omega

/-- Literal one-coordinate normalized centered sum. -/
def actualHistBoxCoord432 (L:ℕ)(p:ℂ):ℂ:=
  (∑j:Fin L,Complex.exp (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*p))/(L:ℂ)

theorem actualHistBoxCoordMul432 (A B:ℕ)(hA:A%2=1)(hB:B%2=1)(p:ℂ):
    actualHistBoxCoord432 (B*A) p=
      actualHistBoxCoord432 A p*actualHistBoxCoord432 B ((A:ℂ)*p):=by
  have hAc:(A:ℂ)≠0:=by exact_mod_cast (show A≠0 by omega)
  have hBc:(B:ℂ)≠0:=by exact_mod_cast (show B≠0 by omega)
  have hc:=actualHistOddCenterMul432 A B hA hB
  have hs:
      (∑j:Fin (B*A),Complex.exp
        (Complex.I*((j.val:ℂ)-((((B*A-1)/2:ℕ):ℂ)))*p))=
      (∑k:Fin A,Complex.exp (Complex.I*((k.val:ℂ)-(((A-1)/2:ℕ):ℂ))*p))*
      (∑j:Fin B,Complex.exp
        (Complex.I*((j.val:ℂ)-(((B-1)/2:ℕ):ℂ))*((A:ℂ)*p))) :=by
    calc
      _=∑x:Fin B×Fin A,Complex.exp
        (Complex.I*(((finProdFinEquiv x).val:ℂ)-(((B*A-1)/2:ℕ):ℂ))*p):=
          (finProdFinEquiv.sum_comp _).symm
      _=∑j:Fin B,∑k:Fin A,
        Complex.exp (Complex.I*((k.val:ℂ)-(((A-1)/2:ℕ):ℂ))*p)*
        Complex.exp (Complex.I*((j.val:ℂ)-(((B-1)/2:ℕ):ℂ))*((A:ℂ)*p)):=by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          rw [←Complex.exp_add]
          congr 1
          simp [finProdFinEquiv_apply_val,hc,Nat.cast_add,Nat.cast_mul]
          ring
      _= _ :=by simp only [←Finset.sum_mul,←Finset.mul_sum]
  unfold actualHistBoxCoord432
  rw [hs,Nat.cast_mul]
  rw [div_mul_div_comm, mul_comm (B:ℂ) (A:ℂ)]

theorem actualHistBoxMul432 (A B:ℕ)(hA:A%2=1)(hB:B%2=1)(p:HistMomentum):
    histBox (B*A) p=histBox A p*histBox B (actualHistScaleUp432 A p):=by
  change (∏i:Fin 4,actualHistBoxCoord432 (B*A) (p i))=
    (∏i:Fin 4,actualHistBoxCoord432 A (p i))*
    (∏i:Fin 4,actualHistBoxCoord432 B ((A:ℂ)*p i))
  simp only [actualHistBoxCoordMul432 A B hA hB,Finset.prod_mul_distrib]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistLineMul432
#print axioms Step17Source.Occupied.HardTwo.actualHistBoxMul432
