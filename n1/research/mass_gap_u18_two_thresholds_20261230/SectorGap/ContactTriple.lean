import SectorGap.ContactColors
import SectorGap.ContactAtoms

/-! # The entire cubic contribution through weight twelve -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
namespace SectorGap.LocalOrder

theorem minimum (p : Factor) : 3 ≤ p.1.weight := by
  rcases p with ⟨(_|_),a⟩ <;> simp [Letter.weight]
  omega

variable {n : ℕ} [NeZero n]

theorem cubic (hn : 2 ≤ n) (x : Site n) (U : Config n) (p q r : Factor)
    (w : p.1.weight + q.1.weight + r.1.weight ≤ 12)
    (a : p.2 ≠ q.2) (b : p.2 ≠ r.2) (c : q.2 ≠ r.2) :
    order (factorAt U x p * (factorAt U x q * factorAt U x r)) =
      factorAt U x p * (factorAt U x q * factorAt U x r) := by
  have hp := minimum p
  have hq := minimum q
  have hr := minimum r
  simp only [expand_factor,Finset.sum_mul,Finset.mul_sum,map_sum,
    smul_mul_assoc,mul_smul_comm,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  by_cases u : parts U x p i = 0
  · simp only [u,zero_smul,smul_zero]
  by_cases v : parts U x q j = 0
  · simp only [v,zero_smul,smul_zero]
  by_cases z : parts U x r k = 0
  · simp only [z,zero_smul,smul_zero]
  have ij := distinct hn U x (p := p) (q := q) (by omega) (by omega) (by omega) a u v
  have ik := distinct hn U x (p := p) (q := r) (by omega) (by omega) (by omega) b u z
  have jk := distinct hn U x (p := q) (q := r) (by omega) (by omega) (by omega) c v z
  rw [compatible_three _ _ _ ij ik jk]

theorem triple (hn : 2 ≤ n) (x : Site n) (d : ℝ) (p q r : Factor)
    (w : wordWeight [p,q,r] ≤ 12) :
    Removed (fun U => polyAt d U x (average (LatticeGap.word [p,q,r]))) := by
  rw [average_word,select_three]
  split
  · rename_i h
    apply unchanged
    intro U
    have t : p.1.weight + q.1.weight + r.1.weight ≤ 12 := by
      simpa [wordWeight,add_assoc] using w
    simp only [one_smul,LatticeGap.word,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,map_mul,polyAt,FreeAlgebra.lift_ι_apply,
      smul_mul_assoc,mul_smul_comm,map_smul,cubic hn x U p q r t h.1 h.2.1 h.2.2]
  exact unchanged (fun U => by simp)

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.minimum
#print axioms SectorGap.LocalOrder.cubic
#print axioms SectorGap.LocalOrder.triple
