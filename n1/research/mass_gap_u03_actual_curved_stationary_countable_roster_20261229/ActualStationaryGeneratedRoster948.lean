import XuGap.ActualStationaryCountableMarkedEval948
import XuGap.ActualStationaryGeneratedJets948

/-! Degree-indexed countable physical coefficient rosters. A generated
product retains literal intermediate endpoint and both original labels,
with all mark slots. Raw matrix product is exactly evaluation. -/
noncomputable section
namespace XuGap.ActualStationaryGeneratedRoster948
open scoped Matrix BigOperators
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryGeneratedJets948
variable {X M L R:Type*} [Fintype X]

structure Family (X M L:Type*) (k:ℕ) where
  coefficient:X→X→L→ℂ
  marks:X→X→L→List M
  degree:∀ x y l,(marks x y l).length=k

def Family.read {k:ℕ} (A:Family X M L k) (u:M→ℂ):Matrix X X ℂ :=
  fun x y=>∑' l,eval u (A.coefficient x y l) (A.marks x y l)

def Family.absRead {k:ℕ} (A:Family X M L k) (u:M→ℂ):Prop :=
  ∀ x y,Summable (fun l=>‖eval u (A.coefficient x y l) (A.marks x y l)‖)

def product {k l:ℕ} (A:Family X M L k) (B:Family X M R l):
    Family X M (X×(L×R)) (k+l) where
  coefficient x z t:=A.coefficient x t.1 t.2.1*B.coefficient t.1 z t.2.2
  marks x z t:=A.marks x t.1 t.2.1++B.marks t.1 z t.2.2
  degree x z t:=by simp [A.degree,B.degree]

theorem product_read {k l:ℕ} (A:Family X M L k) (B:Family X M R l) (u:M→ℂ)
    (ha:A.absRead u) (hb:B.absRead u) :
    (product A B).absRead u ∧ (product A B).read u=A.read u*B.read u := by
  have hpair (x y z:X):=actual_product_eval u (A.coefficient x y) (B.coefficient y z)
    (A.marks x y) (B.marks y z) (ha x y) (hb y z)
  have hs (x z:X): Summable (fun t:X×(L×R)=>‖eval u ((product A B).coefficient x z t) ((product A B).marks x z t)‖) :=
    (summable_prod_of_nonneg (fun _=>norm_nonneg _)).mpr
      ⟨fun y=>(hpair x y z).1,hasSum_fintype _ |>.summable⟩
  refine ⟨hs,?_⟩
  ext x z
  unfold Family.read
  rw [(hs x z).of_norm.tsum_prod,tsum_fintype,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro y _
  exact (hpair x y z).2

end XuGap.ActualStationaryGeneratedRoster948
end
#print axioms XuGap.ActualStationaryGeneratedRoster948.product_read
