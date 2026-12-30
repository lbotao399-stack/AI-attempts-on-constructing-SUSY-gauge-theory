import Recovered.Read
import XuGap.ActualStationaryCurvedQ0Source948

/-! Use the same curved inverse on the two actual comparison errors. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryCompleteGraphBudget948
open XuGap.ActualStationaryCompleteBudgetRead948
variable {M L : Type}
open XuGap.ActualStationaryCompleteGeneratedRead948
variable {E : Chart n M}
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramInverse948
open XuGap.ActualStationaryCurvedQ0Source948
open XuGap.ActualStationaryInverseRoster948
variable {Z : Op n}

structure Comparison (E : Chart n M) (Z : Op n) where
  α : ℝ
  hα : 0 < α
  diagonal : ∀ x, E.d x x = 0
  triangle : ∀ i j k, E.d i k ≤ E.d i j + E.d j k
  transported : Op n
  freeInverse : Op n
  L : ℝ
  δ : ℝ
  C : ℝ
  B : ℝ
  D : ℝ
  side : 1 ≤ L
  small : 0 ≤ δ
  hc : 0 ≤ C
  hb : 0 ≤ B
  hd : 0 ≤ D
  reserve : (D+C*B)*δ*L^68 ≤ 1/2
  error : bound (pure E.d α) (Z-transported) (C*δ*L^54)
  value : bound (pure E.d α) freeInverse (B*L^14)
  product : bound (pure E.d α) (1-transported*freeInverse) (D*δ*L^32)

def Comparison.inverse (G : Comparison E Z) : Op n := curvedInverse Z G.freeInverse

def Comparison.price (G : Comparison E Z) : ℝ := 2*G.B*G.L^14

omit [NeZero n] in
theorem gram_sources (G : Comparison E Z) :
    Z*G.inverse=1 ∧ G.inverse*Z=1 ∧
    bound (pure E.d G.α) G.inverse G.price ∧
    bound (pure E.d G.α) (G.inverse-G.freeInverse)
      (2*G.B*(G.D+G.C*G.B)*G.δ*G.L^82) ∧
    budget (constant (M:=M) G.inverse) E.d E.ρ (G.α/2)
      ((1+(G.α-G.α/2)⁻¹)*G.price) :=
  actual_original_q0 E.d E.ρ _ _ G.hα.le (half_lt_self G.hα)
    E.hd G.diagonal G.triangle Z G.transported G.freeInverse G.L G.δ G.C G.B G.D
    G.side G.small G.hc G.hb G.hd G.reserve G.error G.value G.product

omit [NeZero n] in
theorem gram_edges (G : Comparison E Z) :
    0 ≤ G.price ∧ edges G.inverse G.price := by
  have b := (gram_sources G).2.2.1
  have w := (pure_geometry E.d G.α G.hα.le E.hd G.diagonal G.triangle).1
  have f (i j : Slot n) : ‖G.inverse i j‖ ≤ pure E.d G.α i j * ‖G.inverse i j‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (w i j)
  refine ⟨?_,fun i => (Finset.sum_le_sum (fun j _ => f i j)).trans (b.1 i),
    fun j => (Finset.sum_le_sum (fun i _ => f i j)).trans (b.2 j)⟩
  have t := G.hb
  unfold Comparison.price
  positivity

#print axioms XuGap.MagneticGrid.Recovered.Comparison
#print axioms XuGap.MagneticGrid.Recovered.Comparison.inverse
#print axioms XuGap.MagneticGrid.Recovered.Comparison.price
#print axioms XuGap.MagneticGrid.Recovered.gram_sources
#print axioms XuGap.MagneticGrid.Recovered.gram_edges

end XuGap.MagneticGrid.Recovered
end
