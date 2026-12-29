import XuGap.ActualStationaryGeneratedRoster948

/-! Rooted pretransport coefficients of generated countable families.
Absolute row and column budgets remain attached to the same family
used in the literal matrix read. -/
noncomputable section
namespace XuGap.ActualStationaryGeneratedBudget948
open scoped BigOperators Matrix
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryCountableMarkedRow948
open XuGap.ActualStationaryCountableMarkedProduct948
open XuGap.NativeStationaryMarkedGeometry947 XuGap.NativeStationaryInheritanceWeight947
variable {X L R:Type*} [Fintype X]

def cost {k:ℕ} (A:Family X X L k) (d:X→X→ℝ) (a:ℝ) (x y:X) (l:L):ℝ :=
  rootedWeight a (markedRadius d x y (A.marks x y l))*‖A.coefficient x y l‖

def budget {k:ℕ} (A:Family X X L k) (d:X→X→ℝ) (a B:ℝ):Prop :=
  (∀ x y,Summable (cost A d a x y)) ∧
  (∀ x,∑ y,∑' l,cost A d a x y l≤B) ∧
  (∀ y,∑ x,∑' l,cost A d a x y l≤B)

theorem product_budget {k l:ℕ} (A:Family X X L k) (B:Family X X R l)
    (d:X→X→ℝ) (hd:∀ x y,0≤d x y) (ht:∀ x y z,d x z≤d x y+d y z)
    (a MA MB:ℝ) (ha:0≤a) (hMA:0≤MA) (hMB:0≤MB) (hl:l≤2)
    (hA:budget A d (3*a) MA) (hB:budget B d a MB) :
    budget (product A B) d a (3*MA*MB) := by
  have hF (y z:X) (r:R):(B.marks y z r).length≤2 := (B.degree y z r).trans_le hl
  have hp (x y z:X):=countable_marked_product d hd ht a ha (A.coefficient x y) (B.coefficient y z)
    (A.marks x y) (B.marks y z) x y z (hF y z) (hA.1 x y) (hB.1 y z)
  have hpos (x z:X) (t:X×(L×R)):0≤cost (product A B) d a x z t :=
    mul_nonneg (rootedWeight_nonneg _ _ (marked_radius_nonneg d hd _ _ _)) (norm_nonneg _)
  have hs (x z:X):Summable (cost (product A B) d a x z) :=
    (summable_prod_of_nonneg (hpos x z)).mpr ⟨fun y=>(hp x y z).1,hasSum_fintype _ |>.summable⟩
  obtain ⟨hrow,hcol⟩:=countable_product_rows d hd ht a ha A.coefficient B.coefficient A.marks B.marks hF
    hA.1 hB.1 MA MB hMA hMB hA.2.1 hA.2.2 hB.2.1 hB.2.2
  refine ⟨hs,?_,?_⟩
  · intro x
    simp_rw [(hs x _).tsum_prod,tsum_fintype]
    exact hrow x
  · intro z
    simp_rw [(hs _ z).tsum_prod,tsum_fintype]
    exact hcol z

end XuGap.ActualStationaryGeneratedBudget948
end
#print axioms XuGap.ActualStationaryGeneratedBudget948.product_budget
