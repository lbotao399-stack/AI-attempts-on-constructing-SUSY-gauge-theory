import XuGap.ActualStationaryCompleteFamilyBudget948
import XuGap.ActualStationaryGeneratedRosterAdd948
import Mathlib.Data.Finset.Union

/-! A complete original generated family retains every actual
unmarked path/guard read, even in degree zero. Marks alone and
endpoint distance are not the full query length. Product keeps
both original labels, true intermediate endpoint and support union;
the length price counts multiplicities by addition. -/
noncomputable section
namespace XuGap.ActualStationaryLiteralPathFamily948
open scoped BigOperators Matrix
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryCompletePathBudget948
open XuGap.NativeStationaryInheritanceWeight947

variable {X M L R S:Type*} [Fintype X] [DecidableEq S]

structure LiteralPath (X M L S:Type*) (k:ℕ) where
  source:Family X M L k
  reads:X→X→L→Finset S
  len:X→X→L→ℝ
  nonneg:∀ x y l,0≤len x y l

def concat {k l:ℕ} (A:LiteralPath X M L S k) (B:LiteralPath X M R S l):
    LiteralPath X M (X×(L×R)) S (k+l) where
  source:=product A.source B.source
  reads x z t:=A.reads x t.1 t.2.1 ∪ B.reads t.1 z t.2.2
  len x z t:=A.len x t.1 t.2.1+B.len t.1 z t.2.2
  nonneg x z t:=add_nonneg (A.nonneg x t.1 t.2.1) (B.nonneg t.1 z t.2.2)

def plus {k:ℕ} (A:LiteralPath X M L S k) (B:LiteralPath X M R S k):
    LiteralPath X M (L⊕R) S k where
  source:=addFamily A.source B.source
  reads x y t:=t.elim (A.reads x y) (B.reads x y)
  len x y t:=t.elim (A.len x y) (B.len x y)
  nonneg x y t:=by cases t with | inl l=>exact A.nonneg _ _ _ | inr r=>exact B.nonneg _ _ _

def minus {k:ℕ} (A:LiteralPath X M L S k):LiteralPath X M L S k where
  source:=negFamily A.source
  reads:=A.reads
  len:=A.len
  nonneg:=A.nonneg

def cost {k:ℕ} (A:LiteralPath X M L S k) (a:ℝ) (x y:X) (l:L):ℝ:=
  rootedWeight a (A.len x y l)*‖A.source.coefficient x y l‖

def bound {k:ℕ} (A:LiteralPath X M L S k) (a C:ℝ):Prop:=
  (∀x y,Summable (cost A a x y)) ∧
  (∀x,∑y,∑'l,cost A a x y l≤C) ∧ (∀y,∑x,∑'l,cost A a x y l≤C)

omit [Fintype X] [DecidableEq S] in
theorem cost_nonneg {k:ℕ}(A:LiteralPath X M L S k) (a:ℝ) (x y:X) (l:L):0≤cost A a x y l:=
  mul_nonneg (rootedWeight_nonneg _ _ (A.nonneg _ _ _)) (norm_nonneg _)

theorem concat_budget {k l:ℕ} (A:LiteralPath X M L S k) (B:LiteralPath X M R S l)
    (a C D:ℝ) (hC:0≤C) (hD:0≤D) (hA:bound A a C) (hB:bound B a D):
    bound (concat A B) a (C*D):=by
  let ac(x y:X):ℝ:=∑' l,cost A a x y l
  let bc(y z:X):ℝ:=∑' r,cost B a y z r
  have ha0(x y:X):0≤ac x y:=tsum_nonneg (fun l=>cost_nonneg A _ _ _ l)
  have hb0(y z:X):0≤bc y z:=tsum_nonneg (fun r=>cost_nonneg B _ _ _ r)
  have hp(x y z:X):
      Summable (fun t:L×R=>cost (concat A B) a x z (y,t)) ∧
      (∑'t:L×R,cost (concat A B) a x z (y,t))≤ac x y*bc y z:=by
    obtain ⟨hs,hb⟩:=XuGap.ActualStationaryCountableMarkedProduct948.positive_product_sum
      (cost A a x y) (cost B a y z) (fun l=>cost_nonneg A _ _ _ l) (fun r=>cost_nonneg B _ _ _ r)
      (hA.1 x y) (hB.1 y z)
    have hmaj(t:L×R):cost (concat A B) a x z (y,t)≤cost A a x y t.1*cost B a y z t.2:=by
      unfold cost
      change rootedWeight a (A.len x y t.1+B.len y z t.2)*‖A.source.coefficient x y t.1*B.source.coefficient y z t.2‖≤_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (rootedWeight_add a _ _ (A.nonneg _ _ _) (B.nonneg _ _ _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    have h:=Summable.of_nonneg_of_le (fun t=>cost_nonneg (concat A B) a x z (y,t)) hmaj hs
    exact ⟨h,(h.tsum_le_tsum hmaj hs).trans_eq hb⟩
  have hs(x z:X):Summable (cost (concat A B) a x z):=
    (summable_prod_of_nonneg (fun t=>cost_nonneg (concat A B) a x z t)).mpr
      ⟨fun y=>(hp x y z).1,hasSum_fintype _ |>.summable⟩
  have he(x z:X):(∑'t,cost (concat A B) a x z t)≤∑y,ac x y*bc y z:=by
    rw [(hs x z).tsum_prod,tsum_fintype]
    exact Finset.sum_le_sum (fun y _=>(hp x y z).2)
  refine ⟨hs,?_,?_⟩
  · intro x
    calc
      _≤∑z,∑y,ac x y*bc y z:=Finset.sum_le_sum (fun z _=>he x z)
      _=∑y,∑z,ac x y*bc y z:=Finset.sum_comm
      _=∑y,ac x y*(∑z,bc y z):=by simp only [Finset.mul_sum]
      _≤∑y,ac x y*D:=Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (hB.2.1 y) (ha0 x y))
      _=(∑y,ac x y)*D:=by simp only [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right (hA.2.1 x) hD
  · intro z
    calc
      _≤∑x,∑y,ac x y*bc y z:=Finset.sum_le_sum (fun x _=>he x z)
      _=∑y,∑x,ac x y*bc y z:=Finset.sum_comm
      _=∑y,(∑x,ac x y)*bc y z:=by simp only [Finset.sum_mul]
      _≤∑y,C*bc y z:=Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_right (hA.2.2 y) (hb0 y z))
      _=C*(∑y,bc y z):=by simp only [Finset.mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left (hB.2.2 z) hC

end XuGap.ActualStationaryLiteralPathFamily948
end
#print axioms XuGap.ActualStationaryLiteralPathFamily948.concat_budget
