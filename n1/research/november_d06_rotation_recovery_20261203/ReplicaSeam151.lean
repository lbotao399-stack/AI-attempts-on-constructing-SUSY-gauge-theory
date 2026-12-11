import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite identities only; neither Haar disintegration nor the Wilson pressure
bounds are claimed formalized here. -/
namespace WilsonD06.ReplicaSeam151

def transfer : List (ℝ × ℝ) → ℝ × ℝ
  | [] => (1, 0)
  | (p,q) :: rest =>
    let r := transfer rest
    (p * r.1 + q * r.2, q * r.1 + p * r.2)

theorem transfer_sum (es : List (ℝ × ℝ)) :
    (transfer es).1 + (transfer es).2 =
      (es.map (fun e => e.1 + e.2)).prod := by
  induction es with
  | nil => simp [transfer]
  | cons e es ih =>
    obtain ⟨p,q⟩ := e
    simp only [transfer, List.map_cons, List.prod_cons]
    rw [← ih]
    ring

theorem transfer_diff (es : List (ℝ × ℝ)) :
    (transfer es).1 - (transfer es).2 =
      (es.map (fun e => e.1 - e.2)).prod := by
  induction es with
  | nil => simp [transfer]
  | cons e es ih =>
    obtain ⟨p,q⟩ := e
    simp only [transfer, List.map_cons, List.prod_cons]
    rw [← ih]
    ring

theorem finite_chain_ratio (es : List (ℝ × ℝ)) :
    ((transfer es).1 - (transfer es).2) /
      ((transfer es).1 + (transfer es).2) =
    (es.map (fun e => (e.1 - e.2)/(e.1 + e.2))).prod := by
  rw [transfer_sum, transfer_diff]
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih, div_mul_div_comm]

theorem abs_edge_le_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    |(p-q)/(p+q)| ≤ 1 := by
  rw [abs_div, abs_of_pos (add_pos hp hq), div_le_one (add_pos hp hq)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem flip_edge (p q : ℝ) :
    (q-p)/(q+p) = -((p-q)/(p+q)) := by rw [add_comm q p]; ring

theorem independent_copy_center (xy x y : ℝ) :
    (xy - x*y - x*y + xy)/2 = xy-x*y := by ring

theorem physical_transmit {df dg t Af Ag eps : ℝ}
    (hf : |df| ≤ 2*Af) (hg : |dg| ≤ 2*Ag) (ht : |t| ≤ eps) :
    |df*dg*t/2| ≤ 2*Af*Ag*eps := by
  have hn : 0 ≤ (2:ℝ)*Af := le_trans (abs_nonneg _) hf
  have hm : 0 ≤ (2:ℝ)*Ag := le_trans (abs_nonneg _) hg
  have hfg := mul_le_mul hf hg (abs_nonneg dg) hn
  have h := mul_le_mul hfg ht (abs_nonneg t) (mul_nonneg hn hm)
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem normalized_odds_surface (a b c d a' b' c' d' S : ℝ)
    (ha : |a-a'| ≤ S) (hb : |b-b'| ≤ S)
    (hc : |c-c'| ≤ S) (hd : |d-d'| ≤ S) :
    |(a+b-c-d)/2-(a'+b'-c'-d')/2| ≤ 2*S := by
  obtain ⟨a1,a2⟩ := abs_le.mp ha
  obtain ⟨b1,b2⟩ := abs_le.mp hb
  obtain ⟨c1,c2⟩ := abs_le.mp hc
  obtain ⟨d1,d2⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms transfer_sum
#print axioms transfer_diff
#print axioms finite_chain_ratio
#print axioms abs_edge_le_one
#print axioms flip_edge
#print axioms independent_copy_center
#print axioms physical_transmit
#print axioms normalized_odds_surface
end WilsonD06.ReplicaSeam151
