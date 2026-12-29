import TwoRows

noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000

open Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def lRead (c : ℝ) (Y : E) := (-c) • Y

def gRead (q c : ℝ) (H J : E) := q⁻¹ • (c • H - J)

theorem marked_reading (q c : ℝ) (hq : q ≠ 0) (Y H J : E) :
    -(lRead c Y) - q • gRead q c H J = c • (Y-H) + J := by
  rw [lRead, gRead, smul_inv_smul₀ hq, neg_smul, smul_sub]
  abel

theorem whole_reading (q c : ℝ) (hq : q ≠ 0) (P J : E) :
    -(lRead c P) - q • gRead q c P J = J := by
  rw [marked_reading _ _ hq, sub_self, smul_zero, zero_add]

theorem counterchange (q : ℝ) (L G B : E) :
    -(L-q • B) - q • (G+B) = -L - q • G := by
  rw [smul_add]
  abel

theorem forced (q : ℝ) (L G L' G' : E) :
    -L' - q • G' = -L - q • G ↔ L' = L - q • (G'-G) := by
  rw [smul_sub]
  constructor
  · intro h
    calc
      L' = -(-L' - q • G') - q • G' := by abel
      _ = _ := by rw [h]; abel
  · intro h
    rw [h]
    abel

theorem pair_detector (P : E) (hp : P ≠ 0) (c d : ℝ) (h : c • P = d • P) : c = d := by
  have hh : (c-d) • P = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hp)

theorem flux_unit (a b : ℝ) (h : a * b^2 = 1) (T : E) :
    b • (b • (a • T)) = T := by
  rw [smul_smul, smul_smul, ← pow_two, mul_comm, h, one_smul]

/-- Pairing a curl with the Hessian of the charge profile kills it before restriction. -/
theorem curl {ι : Type*} [Fintype ι] (A : ι → ι → E) (H : ι → ι → ℝ)
    (ha : ∀ i j, A j i = -A i j) (hh : ∀ i j, H j i = H i j) :
    ∑ i, ∑ j, H i j • A i j = 0 := by
  let x := ∑ i, ∑ j, H i j • A i j
  have h : x = -x := by
    unfold x
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ha i j, hh i j, smul_neg]
  have z : (2 : ℝ) • x = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp h]
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

#print axioms Overlap.PhysicalDraw.lRead
#print axioms Overlap.PhysicalDraw.gRead
#print axioms Overlap.PhysicalDraw.marked_reading
#print axioms Overlap.PhysicalDraw.whole_reading
#print axioms Overlap.PhysicalDraw.counterchange
#print axioms Overlap.PhysicalDraw.forced
#print axioms Overlap.PhysicalDraw.pair_detector
#print axioms Overlap.PhysicalDraw.flux_unit
#print axioms Overlap.PhysicalDraw.curl

end Overlap.PhysicalDraw
