import OriginalActualWickGeneratedBase851
import Mathlib.Tactic

/-! The actual finite three-list word carries a literal injective full
physical signed coordinate key. The numerical contraction row is paid
over every possible full target key even if absent from this word.
Restricting to present acceptors for the exact signed polynomial loses
no contributing pair and never increases that positive row. -/
namespace XuGap.ActualWickPhysicalKey851
open ActualWickGeneratedBase851 ActualRecordPathAssignments851
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out K:Type}[LinearOrder Out][Fintype K]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→K→Type}[∀i j,Fintype (P i j)]

theorem actualFullTargetRestrictedSum (key:Fin n↪K)(v:∀i j,P i j→ℝ)
    (hv:∀i j p,0≤v i j p)(i:Fin n):
    (∑ j:Fin n,∑ p:P i (key j),v i (key j) p)≤∑ j:K,∑p:P i j,v i j p:=by
  classical
  let F:=fun j:K=>∑ p:P i j,v i j p
  change (∑j:Fin n,F (key j))≤∑j:K,F j
  rw [←Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>
    Finset.sum_nonneg (fun p _=>hv i j p))

theorem actualFullPhysicalKeyBaseBound (key:Fin n↪K)
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b s:ℝ)(out:Finset Out)
    (hh:0<h)(hb:0<b)
    (ho:∀i p,‖a i p‖≤wo i p)(hp:∀i j p,‖c i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b):
   ‖originalActualBaseRead a (fun i j=>c i (key j)) target h out‖≤(s+2*(Real.sqrt b/h))^n:=by
  exact actualOriginalFiniteBaseBound a (fun i j=>c i (key j)) target wo
    (fun i j=>wp i (key j)) h b s out hh hb ho (fun i j p=>hp i (key j) p) hopen
    (fun i=>(actualFullTargetRestrictedSum key wp
        (fun i j p=>(norm_nonneg _).trans (hp i j p)) i).trans (hpair i))

end
end XuGap.ActualWickPhysicalKey851
#print axioms XuGap.ActualWickPhysicalKey851.actualFullTargetRestrictedSum
#print axioms XuGap.ActualWickPhysicalKey851.actualFullPhysicalKeyBaseBound
