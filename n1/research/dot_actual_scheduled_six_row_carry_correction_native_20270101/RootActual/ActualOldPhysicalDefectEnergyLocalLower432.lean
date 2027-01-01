import ActualOldPhysicalGramDefectEnergySplit432
import ActualOldPhysicalDefectWeightedPrice432

/-! The original two-strike error budget is local in the physical output
index.  No uniform global gauge smallness is introduced here. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
variable {F C D : Type*} [Fintype F] [Fintype C] [Fintype D] [DecidableEq C]

theorem actualOldPhysicalGramDefectSymm432
    (M:Matrix F C ℝ)(N:Matrix D C ℝ):
    (Mᵀ*M+Nᵀ*N-1)ᵀ=Mᵀ*M+Nᵀ*N-1 := by
  simp [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_mul]

theorem actualOldPhysicalDotLocalLower432 (u v:C→ℝ):
    -(∑ i:C, |u i| * |v i|) ≤ u ⬝ᵥ v := by
  calc
    -(∑ i:C, |u i| * |v i|) = ∑ i:C, -( |u i| * |v i| ) := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ i:C,u i*v i := Finset.sum_le_sum fun i _ => by
      rw [← abs_mul]
      exact neg_abs_le _

theorem actualOldPhysicalDefectEnergyLocalLower432
    (M:Matrix F C ℝ)(N:Matrix D C ℝ)(e:F→ℝ)(E:C→ℝ):
    let G:=Mᵀ*M+Nᵀ*N-1
    let R:=Mᵀ*ᵥe-E
    (e-M*ᵥE)⬝ᵥ(e-M*ᵥE) + (N*ᵥE)⬝ᵥ(N*ᵥE)
      - (∑ i:C, E i^2 * ∑ j:C, |G i j|)
      - 2*(∑ i:C, |E i| * |R i|) ≤ e⬝ᵥe-E⬝ᵥE := by
  dsimp only
  have hd := actualOldPhysicalGramDefectEnergySplit432 M N e E
  have hG := actualOldPhysicalDefectWeightedPrice432 (Mᵀ*M+Nᵀ*N-1)
    (actualOldPhysicalGramDefectSymm432 M N) E
  have hG' := (le_abs_self (E⬝ᵥ((Mᵀ*M+Nᵀ*N-1)*ᵥE))).trans hG
  have hR := actualOldPhysicalDotLocalLower432 E (Mᵀ*ᵥe-E)
  linarith

theorem actualOldPhysicalDefectEnergyPricedLower432
    (M:Matrix F C ℝ)(N:Matrix D C ℝ)(e:F→ℝ)(E:C→ℝ)
    (g r:C→ℝ)
    (hg:∀i:C, (∑ j:C, |((Mᵀ*M+Nᵀ*N-1 : Matrix C C ℝ)) i j|)≤g i)
    (hr:∀i:C, |(Mᵀ*ᵥe-E) i|≤r i):
    (e-M*ᵥE)⬝ᵥ(e-M*ᵥE)+(N*ᵥE)⬝ᵥ(N*ᵥE)
      - (∑ i:C, E i^2*g i) - 2*(∑ i:C, |E i| *r i)
       ≤ e⬝ᵥe-E⬝ᵥE := by
  have h := actualOldPhysicalDefectEnergyLocalLower432 M N e E
  dsimp only at h
  have hg' : (∑ i:C,E i^2 * ∑ j:C, |((Mᵀ*M+Nᵀ*N-1 : Matrix C C ℝ)) i j|)
      ≤ ∑ i:C,E i^2*g i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (sq_nonneg _)
  have hr' : (∑ i:C, |E i| * |(Mᵀ*ᵥe-E) i|)≤∑ i:C,|E i| *r i :=
    Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
  linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalDefectEnergyPricedLower432
