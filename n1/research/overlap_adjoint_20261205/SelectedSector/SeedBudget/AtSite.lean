import SeedBudget.Keys

/-! Partition the same six raw families and the selected scalar affine subtraction by their true anchors. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851
  ActualCompulsoryOwnerFinal851
variable {Y F B C K A : Type} [Fintype Y] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [DecidableEq C]

def atSite (x y : Y) : Bool := by classical exact decide (x = y)

theorem partition {I : Type} [Fintype I] (m : Y → Bool) (a : I → Y) (v : I → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x => m x = true),
      ∑ i, if atSite x (a i) then v i else 0) =
      ∑ i, if m (a i) then v i else 0 := by
  classical
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => by simp [atSite])

theorem raw (m : Y → Bool) (f : F → Y) (b : B → Y) (c : C → Y) (k : K → Y)
    (D : Rows F B C K) :
    (∑ x ∈ Finset.univ.filter (fun x => m x = true), rawOwnedEnergy (atSite x) f b c k D) =
      rawOwnedEnergy m f b c k D := by
  simp only [← rawAnchorExact]
  exact partition _ _ _

theorem subtraction (m : Y → Bool) (a : A → Y) (s : A → Bool) (u : A → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x => m x = true), negativeAffine (atSite x) a s u) =
      negativeAffine m a s u := by
  simp only [negativeAffine,ite_and]
  exact partition _ _ (fun i => if s i then -(u i)^2/2 else 0)

theorem combine (m : Y → Bool) (f : F → Y) (b : B → Y) (c : C → Y) (k : K → Y)
    (D : Rows F B C K) (a : A → Y) (s : A → Bool) (u : A → ℝ) (w : ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x => m x = true),
      (w*rawOwnedEnergy (atSite x) f b c k D + negativeAffine (atSite x) a s u)) =
      w*rawOwnedEnergy m f b c k D + negativeAffine m a s u := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum,raw,subtraction]

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.atSite
#print axioms XuGap.SeedBudget.partition
#print axioms XuGap.SeedBudget.raw
#print axioms XuGap.SeedBudget.subtraction
#print axioms XuGap.SeedBudget.combine
