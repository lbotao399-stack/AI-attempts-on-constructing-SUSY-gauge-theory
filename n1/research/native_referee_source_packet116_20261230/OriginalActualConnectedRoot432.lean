import OriginalActualCompleteThreeListPrice948
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Tactic

/-! The complete positive rooted path price of the literal one-cross
W_hat coefficient. The physical slot and particle/hole tag remain explicit.
The W(2/4) generator supplies its actual finite path labels at the struck
slot; their price is a sum of individual grouped occurrences, never an
unrooted tensor total or an absolute value after cancellation. -/
namespace OriginalActualConnectedRoot432
open OriginalActualCompletePathMatrix948 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section

abbrev Letter (n:ℕ):=Bool×Slot n

structure RootedW (n d:ℕ) where
  Path : Letter n → Type
  finite : ∀ y,Fintype (Path y)
  coef : ∀ y,Path y→ℂ
  weight : ∀ y,Path y→ℝ
  nonneg : ∀ y p,0≤weight y p
  remaining : ∀ y,Path y→Fin d→Letter n

variable {n m d:ℕ}
def rootPrice (W:RootedW n d)(y:Letter n):ℝ:=by
  letI:=W.finite y
  exact ∑ p,‖W.coef y p‖*W.weight y p

def opRow (O:PathMatrix (Letter n) (Letter m))(x:Letter n):ℝ:=
  ∑ z,absPrice O x z

theorem opRow_nonneg (O:PathMatrix (Letter n) (Letter m))(x:Letter n):
    0≤opRow O x:=Finset.sum_nonneg (fun z _=>absPrice_nonneg O x z)

def vertexOpen (W:RootedW n d)(O:PathMatrix (Letter n) (Letter m))(y:Letter n):ℝ:=by
  letI:=W.finite y
  exact ∑ p,(‖W.coef y p‖*W.weight y p)*
    ∏ i:Fin d,opRow O (W.remaining y p i)

theorem vertexOpen_bound (W:RootedW n d)(O:PathMatrix (Letter n) (Letter m))
    (w e:ℝ)(he:0≤e)(hW:∀ y,rootPrice W y≤w)(hO:PathRow O e)(y:Letter n):
    vertexOpen W O y≤w*e^d:=by
  letI:=W.finite y
  unfold vertexOpen
  calc
    _≤∑ p,(‖W.coef y p‖*W.weight y p)*e^d:=by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (W.nonneg y p))
      rw [show e^d=∏ i:Fin d,e by simp]
      apply Finset.prod_le_prod
      · intro i _
        exact opRow_nonneg O _
      · intro i _
        exact hO _
    _=rootPrice W y*e^d:=by rw [rootPrice,Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (hW y) (pow_nonneg he _)

/-- For the three remaining actual slots, the unpaired one is r;
the other two remain in their physical original order. -/
def tailPair (r:Fin 3):Fin 3×Fin 3:=![(1,2),(0,2),(0,1)] r

def vertexClosed (W:RootedW n 3)(C:PathMatrix (Letter n) (Letter n))
    (O:PathMatrix (Letter n) (Letter m))(y:Letter n):ℝ:=by
  letI:=W.finite y
  exact ∑ p,(‖W.coef y p‖*W.weight y p)*
    ∑ r:Fin 3,absPrice C (W.remaining y p (tailPair r).1)
      (W.remaining y p (tailPair r).2)*opRow O (W.remaining y p r)

theorem contraction_entry_bound (C:PathMatrix (Letter n) (Letter n))(c:ℝ)
    (hC:PathRow C c)(x y:Letter n):absPrice C x y≤c:=
  (Finset.single_le_sum (f:=fun z=>absPrice C x z)
    (fun z _=>absPrice_nonneg C x z) (Finset.mem_univ y)).trans (hC x)

theorem vertexClosed_bound (W:RootedW n 3)(C:PathMatrix (Letter n) (Letter n))
    (O:PathMatrix (Letter n) (Letter m))(w c e:ℝ)(hc:0≤c)(he:0≤e)
    (hW:∀ y,rootPrice W y≤w)(hC:PathRow C c)(hO:PathRow O e)(y:Letter n):
    vertexClosed W C O y≤w*(3*c*e):=by
  letI:=W.finite y
  unfold vertexClosed
  calc
    _≤∑ p,(‖W.coef y p‖*W.weight y p)*(3*c*e):=by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (W.nonneg y p))
      calc
        _≤∑ r:Fin 3,c*e:=by
          apply Finset.sum_le_sum
          intro r _
          exact mul_le_mul (contraction_entry_bound C c hC _ _) (hO _)
            (opRow_nonneg O _) hc
        _=_:=by simp;ring
    _=rootPrice W y*(3*c*e):=by rw [rootPrice,Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (hW y) (by positivity)

def attachRoot (L:PathMatrix (Letter m) (Letter n))
    (C:PathMatrix (Letter n) (Letter n))(v:Letter n→ℝ)(o:Letter m):ℝ:=
  ∑ x,absPrice L o x*(∑ y,absPrice C x y*v y)

theorem attachRoot_bound (L:PathMatrix (Letter m) (Letter n))
    (C:PathMatrix (Letter n) (Letter n))(v:Letter n→ℝ)(l c b:ℝ)
    (hc:0≤c)(hb:0≤b)(hL:PathRow L l)(hC:PathRow C c)(hv:∀ y,v y≤b)(o:Letter m):
    attachRoot L C v o≤l*c*b:=by
  have h (x:Letter n):(∑ y,absPrice C x y*v y)≤c*b:=by
    calc
      _≤∑ y,absPrice C x y*b:=Finset.sum_le_sum
        (fun y _=>mul_le_mul_of_nonneg_left (hv y) (absPrice_nonneg C x y))
      _=(∑ y,absPrice C x y)*b:=by rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right (hC x) hb
  unfold attachRoot
  calc
    _≤∑ x,absPrice L o x*(c*b):=Finset.sum_le_sum
      (fun x _=>mul_le_mul_of_nonneg_left (h x) (absPrice_nonneg L o x))
    _=(∑ x,absPrice L o x)*(c*b):=by rw [Finset.sum_mul]
    _≤l*(c*b):=mul_le_mul_of_nonneg_right (hL o) (mul_nonneg hc hb)
    _=_:=by ring

/-- Exact positive enumeration of all one-cross record types: W2
has two possible struck slots, W4 has four, and the remaining
three slots are all open or one of the three physical internal pairs. -/
def connectedPrice (L:PathMatrix (Letter m) (Letter n))
    (C:PathMatrix (Letter n) (Letter n))(O:PathMatrix (Letter n) (Letter m))
    (W2:Fin 2→RootedW n 1)(W4:Fin 4→RootedW n 3)(o:Letter m):ℝ:=
  (∑ i:Fin 2,attachRoot L C (vertexOpen (W2 i) O) o)+
  ∑ i:Fin 4,(attachRoot L C (vertexOpen (W4 i) O) o+
    attachRoot L C (vertexClosed (W4 i) C O) o)

theorem actualConnectedRoot_bound (L:PathMatrix (Letter m) (Letter n))
    (C:PathMatrix (Letter n) (Letter n))(O:PathMatrix (Letter n) (Letter m))
    (W2:Fin 2→RootedW n 1)(W4:Fin 4→RootedW n 3)(o:Letter m)
    (l c e w2 w4:ℝ)(hc:0≤c)(he:0≤e)(hw2:0≤w2)(hw4:0≤w4)
    (hL:PathRow L l)(hC:PathRow C c)(hO:PathRow O e)
    (hW2:∀ i y,rootPrice (W2 i) y≤w2)(hW4:∀ i y,rootPrice (W4 i) y≤w4):
    connectedPrice L C O W2 W4 o≤l*(2*w2*c*e+4*w4*c*(e^3+3*c*e)):=by
  have htwo(i:Fin 2):attachRoot L C (vertexOpen (W2 i) O) o≤l*c*(w2*e):=by
    apply attachRoot_bound L C _ _ _ _ hc (by positivity) hL hC
    intro y
    simpa only [pow_one] using vertexOpen_bound (W2 i) O w2 e he (hW2 i) hO y
  have hthree(i:Fin 4):attachRoot L C (vertexOpen (W4 i) O) o≤l*c*(w4*e^3):=
    attachRoot_bound L C _ _ _ _ hc (by positivity) hL hC
      (vertexOpen_bound (W4 i) O w4 e he (hW4 i) hO) o
  have hone(i:Fin 4):attachRoot L C (vertexClosed (W4 i) C O) o≤l*c*(w4*(3*c*e)):=
    attachRoot_bound L C _ _ _ _ hc (by positivity) hL hC
      (vertexClosed_bound (W4 i) C O w4 c e hc he (hW4 i) hC hO) o
  unfold connectedPrice
  calc
    _≤(∑ i:Fin 2,l*c*(w2*e))+
      ∑ i:Fin 4,(l*c*(w4*e^3)+l*c*(w4*(3*c*e))):=by
        exact add_le_add (Finset.sum_le_sum (fun i _=>htwo i))
          (Finset.sum_le_sum (fun i _=>add_le_add (hthree i) (hone i)))
    _=_:=by simp;ring

end
end OriginalActualConnectedRoot432
#print axioms OriginalActualConnectedRoot432.opRow_nonneg
#print axioms OriginalActualConnectedRoot432.vertexOpen_bound
#print axioms OriginalActualConnectedRoot432.contraction_entry_bound
#print axioms OriginalActualConnectedRoot432.vertexClosed_bound
#print axioms OriginalActualConnectedRoot432.attachRoot_bound
#print axioms OriginalActualConnectedRoot432.actualConnectedRoot_bound
