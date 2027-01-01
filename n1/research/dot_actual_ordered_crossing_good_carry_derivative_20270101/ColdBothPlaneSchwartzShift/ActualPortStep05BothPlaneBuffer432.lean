import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.Abs
/-! Original ScheduleReflection §5 and GramBuffer §1 geometry in
lifted time coordinates. Both planes dilate simultaneously; every
actual dependency edge must have its true registered radius. The
lemma does not invent the instruction roster or assume independence
of the final interacting measure. -/
namespace Paper
set_option maxHeartbeats 300000

theorem actualPortStep05BothPlaneBuffer432 (L b B B' lo hi x y:ℤ)
    (hL:0≤L)(hl:lo+B≤x)(hr:x≤hi-B)
    (hread:|y-L*x|≤b)(hmargin:B'+2≤L*B-b):
    L*lo+B'+2≤y ∧ y≤L*hi-B'-2:=by
  have hreadL:= (abs_le.mp hread).1
  have hreadR:= (abs_le.mp hread).2
  have hll:=mul_le_mul_of_nonneg_left hl hL
  have hrr:=mul_le_mul_of_nonneg_left hr hL
  constructor <;> nlinarith

/-- The complete support of a finite ordered word is the union of
the read positions. Repeated/overlapping reads are not removed. -/
theorem actualPortStep05BothPlaneBuffers432 {I J:Type*}
    (L b B B' lo hi:ℤ)(hL:0≤L)(hmargin:B'+2≤L*B-b)
    (x:I→ℤ)(y:J→ℤ)(parent:J→I)
    (hbase:∀i,lo+B≤x i ∧ x i≤hi-B)
    (hread:∀j,|y j-L*x (parent j)|≤b):
    ∀j,L*lo+B'+2≤y j ∧ y j≤L*hi-B'-2:=
  fun j=>actualPortStep05BothPlaneBuffer432 L b B B' lo hi (x (parent j)) (y j)
    hL (hbase (parent j)).1 (hbase (parent j)).2 (hread j) hmargin

/-- Same recurrence all actual levels, with each read inherited from
one actual prior read. The tighter +2 margin is retained per step. -/
theorem actualPortStep05BothPlaneBufferChain432
    (L b B lo hi x y:ℕ→ℤ)
    (hL:∀l,0≤L l)(hlo:∀l,lo (l+1)=L l*lo l)
    (hhi:∀l,hi (l+1)=L l*hi l)
    (hmargin:∀l,B (l+1)+2≤L l*B l-b l)
    (hread:∀l,|x (l+1)-L l*x l|≤b l)
    (h0:lo 0+B 0≤x 0 ∧ x 0≤hi 0-B 0):
    ∀ l,lo l+B l≤x l ∧ x l≤hi l-B l:=by
  intro l
  induction l with
  | zero=>exact h0
  | succ l ih=>
    have hp:=actualPortStep05BothPlaneBuffer432 (L l) (b l) (B l) (B (l+1))
      (lo l) (hi l) (x l) (x (l+1)) (hL l) ih.1 ih.2 (hread l) (hmargin l)
    rw [hlo,hhi]
    constructor <;> linarith [hp.1,hp.2]
end Paper
#print axioms Paper.actualPortStep05BothPlaneBuffer432
#print axioms Paper.actualPortStep05BothPlaneBuffers432
#print axioms Paper.actualPortStep05BothPlaneBufferChain432
