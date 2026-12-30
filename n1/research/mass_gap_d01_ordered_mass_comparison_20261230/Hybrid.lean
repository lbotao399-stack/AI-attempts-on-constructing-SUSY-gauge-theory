import LatticeDag.Scalar

/-! Shift a suffix by its scalar subtractions, retaining the prefix and the actual field order. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {n : ℕ} [NeZero n] {β m : ℝ}
variable {A : Mark → Config n → Obs n} {e : Mark → ℂ}

def displaced (A : Mark → Config n → Obs n) (e : Mark → ℂ) (p : Mark) : Config n → Obs n :=
  A p - e p • 1

def hybrid (β m : ℝ) (A : Mark → Config n → Obs n) (e : Mark → ℂ) (u v : Word) : ℂ :=
  expect β m ((u.map A).prod * (v.map (displaced A e)).prod)

def baseWord (β m : ℝ) (A : Mark → Config n → Obs n) (w : Word) : ℂ :=
  expect β m (w.map A).prod

theorem displaced_good (hA : ∀ p, A p ∈ Good n) (e : Mark → ℂ) (p : Mark) :
    displaced A e p ∈ Good n :=
  (Good n).sub_mem (hA p) ((Good n).smul_mem _ (good_const 1))

theorem product_good (hA : ∀ p, A p ∈ Good n) (u : Word) : (u.map A).prod ∈ Good n := by
  apply good_list
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.1 hx
  exact hA p

theorem hybrid_head (β m : ℝ) (hA : ∀ p, A p ∈ Good n)
    (e : Mark → ℂ) (u v : Word) (p : Mark) :
    hybrid β m A e u (p :: v) =
      hybrid β m A e (u ++ [p]) v - e p * hybrid β m A e u v := by
  have iden : (u.map A).prod * ((p :: v).map (displaced A e)).prod =
      ((u ++ [p]).map A).prod * (v.map (displaced A e)).prod -
      e p • ((u.map A).prod * (v.map (displaced A e)).prod) := by
    rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, displaced, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm,
      mul_assoc]
  have g := product_good (displaced_good hA e) v
  unfold hybrid
  rw [iden, expect_sub β m (good_mul (product_good hA _) g) (good_mul (product_good hA _) g)]

theorem hybrid_end (β m : ℝ) (A : Mark → Config n → Obs n) (e : Mark → ℂ) (u : Word) :
    hybrid β m A e u [] = baseWord β m A (u ++ []) := by
  simp only [hybrid, baseWord, List.map_nil, List.prod_nil, mul_one, List.append_nil]

#print axioms OrderedMass.displaced
#print axioms OrderedMass.hybrid
#print axioms OrderedMass.baseWord
#print axioms OrderedMass.displaced_good
#print axioms OrderedMass.product_good
#print axioms OrderedMass.hybrid_head
#print axioms OrderedMass.hybrid_end

end OrderedMass
end
