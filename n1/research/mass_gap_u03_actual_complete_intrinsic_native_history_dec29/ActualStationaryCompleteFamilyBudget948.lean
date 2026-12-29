import XuGap.ActualStationaryGeneratedRoster948
import XuGap.ActualStationaryCompletePathRows948

/-! Rooted pretransport coefficients of generated countable families.
Absolute row and column budgets remain attached to the same family
used in the literal matrix read. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteFamilyBudget948
open scoped BigOperators Matrix
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryCompletePathRows948
open XuGap.ActualStationaryCompletePathBudget948 XuGap.ActualStationaryCompleteRadius948
open XuGap.NativeStationaryMarkedGeometry947 XuGap.NativeStationaryInheritanceWeight947
variable {X M L R:Type*} [Fintype X]

def cost {k:ℕ} (A:Family X M L k) (d:X→X→ℝ) (ρ:X→M→ℝ) (a:ℝ) (x y:X) (l:L):ℝ :=
  rootedWeight a (completeRadius d ρ x y (A.marks x y l))*‖A.coefficient x y l‖

def budget {k:ℕ} (A:Family X M L k) (d:X→X→ℝ) (ρ:X→M→ℝ) (a B:ℝ):Prop :=
  (∀ x y,Summable (cost A d ρ a x y)) ∧
  (∀ x,∑ y,∑' l,cost A d ρ a x y l≤B) ∧
  (∀ y,∑ x,∑' l,cost A d ρ a x y l≤B)

theorem product_budget {k l:ℕ} (A:Family X M L k) (B:Family X M R l)
    (d:X→X→ℝ) (ρ:X→M→ℝ) (hd:∀ x y,0≤d x y)
    (hρ0:∀ x m,0≤ρ x m) (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z)
    (a MA MB:ℝ) (ha:0≤a) (hMA:0≤MA) (hMB:0≤MB) (hl:l≤2)
    (hA:budget A d ρ (3*a) MA) (hB:budget B d ρ a MB) :
    budget (product A B) d ρ a (3*MA*MB) := by
  have hF (y z:X) (r:R):(B.marks y z r).length≤2 := (B.degree y z r).trans_le hl
  have hp (x y z:X):=complete_path_product (A.coefficient x y) (B.coefficient y z)
    (fun l=>completeRadius d ρ x y (A.marks x y l)) (fun r=>completeRadius d ρ y z (B.marks y z r))
    (fun t=>completeRadius d ρ x z (A.marks x y t.1++B.marks y z t.2)) a ha
    (fun _=>completeRadius_nonneg d ρ hd hρ0 _ _ _) (fun _=>completeRadius_nonneg d ρ hd hρ0 _ _ _)
    (fun _=>completeRadius_nonneg d ρ hd hρ0 _ _ _)
    (fun t=>completeRadius_mul d ρ hd hρ0 ht hρ x y z (A.marks x y t.1) (B.marks y z t.2) (hF y z t.2))
    (hA.1 x y) (hB.1 y z)
  have hpos (x z:X) (t:X×(L×R)):0≤cost (product A B) d ρ a x z t :=
    mul_nonneg (rootedWeight_nonneg _ _ (completeRadius_nonneg d ρ hd hρ0 _ _ _)) (norm_nonneg _)
  have hs (x z:X):Summable (cost (product A B) d ρ a x z) :=
    (summable_prod_of_nonneg (hpos x z)).mpr ⟨fun y=>(hp x y z).1,hasSum_fintype _ |>.summable⟩
  obtain ⟨hrow,hcol⟩:=complete_product_rows d ρ hd hρ0 hρ ht a ha A.coefficient B.coefficient A.marks B.marks hF
    hA.1 hB.1 MA MB hMA hMB hA.2.1 hA.2.2 hB.2.1 hB.2.2
  refine ⟨hs,?_,?_⟩
  · intro x
    simp_rw [(hs x _).tsum_prod,tsum_fintype]
    exact hrow x
  · intro z
    simp_rw [(hs _ z).tsum_prod,tsum_fintype]
    exact hcol z

end XuGap.ActualStationaryCompleteFamilyBudget948
end
#print axioms XuGap.ActualStationaryCompleteFamilyBudget948.product_budget
