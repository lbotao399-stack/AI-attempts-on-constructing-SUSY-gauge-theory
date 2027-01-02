import PriceFace
import PriceScale

/-! # The smooth part of the face correction in the native derivative norm -/
set_option maxHeartbeats 600000
namespace Paper.Occupied
open Function YM YM.WilsonStartup YM.Lattice YM.RG YM.Wilson
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

variable {G : Gauge} {n : Side} {f : ℝ → ℝ}

theorem price_edge_directions (b : BudgetPoint) (p : WilsonStartup.Cell n)
    {o : Site n} (ho : o ∈ touched p) (l : List (Directions G n))
    (ha : ∀ A ∈ l, b.dirBound o A) :
    ‖fun i : Fin l.length => l.get i ∘ edges p‖ ≤ b.threshold * 5 ^ b.power := by
  have ht := b.threshold_pos
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have he := visit_near p (edges_visit p j)
  have hy := visit_near p ho
  have hd := separation_triangle (edges p j).1 p.1 o
  rw [separation_comm p.1 o] at hd
  have hs : separation (edges p j).1 o ≤ 4 := by omega
  refine (ha (l.get i) (l.get_mem i) (edges p j)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by have hh : (separation (edges p j).1 o : ℝ) ≤ 4 := by exact_mod_cast hs
        linarith) _) ht.le

theorem priceFace_budget (G : Gauge) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) (k P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : BudgetPoint, b.order = k → b.power = P → b.threshold ≤ 1 →
      ∀ {n : Side} (p : WilsonStartup.Cell n) (o : Site n), o ∈ touched p →
        b.supBounds o (touched p) (priceFace G f p) (C * b.threshold ^ 4) := by
  choose C hc H using fun j : Fin (k+1) => priceJet_small G hf hf0 hf1 j.val (5^P)
  have hp : ∀ j, 0 ≤ C j := fun j => (hc j).le
  refine ⟨∑ j, C j, Finset.sum_pos (fun j _ => hc j) Finset.univ_nonempty,?_⟩
  intro b hk hP ht n p o ho
  refine ⟨mul_nonneg (Finset.sum_nonneg fun j _ => hp j) (by positivity),?_⟩
  intro U hu l hl ha
  have hv := price_edge_directions b p ho l ha
  rw [hP] at hv
  let j : Fin (k+1) := ⟨l.length,Nat.lt_succ_of_le (hl.trans_eq hk)⟩
  have hcj : C j ≤ ∑ i, C i := Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)
  have ht' : G.chord (Quad.read (U ∘ edges p)) ≤ b.threshold := by
    rw [read_edges]; exact healthy_chord _ _ hu
  have h := H j (U ∘ edges p) (fun i => l.get i ∘ edges p) _ b.threshold_pos ht hv ht'
  have he : l.map (fun A => A ∘ edges p) =
      List.ofFn (fun i : Fin l.length => l.get i ∘ edges p) := by
    have hh := List.map_ofFn (f:=l.get) (g:=fun A => A ∘ edges p)
    rw [List.ofFn_get] at hh
    exact hh
  rw [priceFace_jet,he]
  exact h.trans (mul_le_mul_of_nonneg_right hcj (by positivity))

end
end Paper.Occupied
