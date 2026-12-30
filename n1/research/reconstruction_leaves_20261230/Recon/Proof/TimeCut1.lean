import Recon.Proof.SmoothTools

/-!
# Tools for `TimeCut`: words near a list of centres

`Near r c w`: the word `w` has the labels of the list `c`, and its tests lie in the balls of radius `r` around the points of `c`.
-/

noncomputable section
open scoped Topology ContDiff
open Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth.TC

/-- Labels with points. -/
abbrev Cen := List (Label × E4)

/-- The word has the labels of `c` and supports near its points. -/
def Near (r : ℝ) (c : Cen) (w : Wd) : Prop := List.Forall₂ (fun p q => q.1 = p.1 ∧ tsupport q.2 ⊆ closedBall p.2 r) c w

/-- The points are ordered in time. -/
def OC (c : Cen) : Prop := c.Pairwise fun p q => p.2 0 < q.2 0

/-- The product of the seminorms of the tests. -/
def P (m : ℕ) (w : Wd) : ℝ := (w.map fun p => sn m p.2).prod

/-- The centres moved by `v`. -/
def mvC (v : E4) (c : Cen) : Cen := c.map fun p => (p.1, p.2 + v)

/-- The reflected centres. -/
def reC (θ : Fin 4 → Label → Label) (c : Cen) : Cen := (c.map fun p => (θ 0 p.1, BoundsSplit.flip 0 p.2)).reverse

theorem P_nonneg (m : ℕ) (w : Wd) : 0 ≤ P m w := List.prod_nonneg fun x hx => by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact sn_nonneg _ _

theorem P_append (m : ℕ) (u v : Wd) : P m (u ++ v) = P m u * P m v := by simp [P]

theorem P_ofFn {k : ℕ} (m : ℕ) (V : Fin k → Label) (f : Fin k → Test) : P m (List.ofFn fun i => (V i, f i)) = ∏ i, sn m (f i) := by
  unfold P; rw [List.map_ofFn, List.prod_ofFn]; rfl

/-- A bound for each letter gives a bound of the product. -/
theorem P_map (g : Label × Test → Label × Test) {m m' : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ p, sn m (g p).2 ≤ C * sn m' p.2) (w : Wd) :
    P m (w.map g) ≤ C ^ w.length * P m' w := by
  induction w with
  | nil => simp [P]
  | cons p w ih =>
    have e : P m ((p :: w).map g) = sn m (g p).2 * P m (w.map g) := by simp [P]
    have e' : P m' (p :: w) = sn m' p.2 * P m' w := by simp [P]
    rw [e, e', List.length_cons, pow_succ]
    calc _ ≤ (C * sn m' p.2) * (C ^ w.length * P m' w) := mul_le_mul (h p) ih (P_nonneg _ _) (mul_nonneg hC (sn_nonneg _ _))
      _ = _ := by ring

theorem P_mono {m m' : ℕ} (h : m ≤ m') (w : Wd) : P m w ≤ P m' w := by
  simpa using P_map id zero_le_one (fun p => by simpa using sn_mono h p.2) w

/-! ## Seminorms of moved and reflected tests -/

theorem exists_shift_bound (v : E4) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test, sn m (shiftT v f) ≤ C * sn m f := by
  refine ⟨(1 + ‖v‖) ^ m * 2 ^ m, by positivity, fun f => sn_le (mul_nonneg (by positivity) (sn_nonneg _ _)) fun k hk n hn x => ?_⟩
  have e : iteratedFDeriv ℝ n (shiftT v f) x = iteratedFDeriv ℝ n f (x - v) := iteratedFDeriv_comp_sub n v x
  have h := pow_le_sn (le_refl m) hn f (x - v)
  have h1 : ‖x‖ ≤ (1 + ‖v‖) * (1 + ‖x - v‖) := by
    have := norm_add_le (x - v) v
    rw [sub_add_cancel] at this
    nlinarith [norm_nonneg v, norm_nonneg (x - v), mul_nonneg (norm_nonneg v) (norm_nonneg (x - v))]
  have h2 : ‖x‖ ^ k ≤ (1 + ‖v‖) ^ m * (1 + ‖x - v‖) ^ m := by
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 k).trans (pow_le_pow_right₀ ?_ hk)
    nlinarith [norm_nonneg v, norm_nonneg (x - v), mul_nonneg (norm_nonneg v) (norm_nonneg (x - v))]
  rw [e]
  calc _ ≤ ((1 + ‖v‖) ^ m * (1 + ‖x - v‖) ^ m) * ‖iteratedFDeriv ℝ n f (x - v)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = (1 + ‖v‖) ^ m * ((1 + ‖x - v‖) ^ m * ‖iteratedFDeriv ℝ n f (x - v)‖) := by ring
    _ ≤ (1 + ‖v‖) ^ m * (2 ^ m * sn m f) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem refl_bound (m : ℕ) (f : Test) : sn m (reflT 0 f) ≤ 1 * sn m f := by
  rw [one_mul]
  refine sn_le (sn_nonneg _ _) fun k hk n hn x => ?_
  have h1 : iteratedFDeriv ℝ n (reflT 0 f) x = iteratedFDeriv ℝ n (Complex.conjLIE ∘ (f ∘ BoundsSplit.flip 0)) x := rfl
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, ← (BoundsSplit.flip 0).norm_map x]
  exact le_sn hk hn f _

theorem P_mv (v : E4) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, P m (mv v w) ≤ C ^ w.length * P m w := by
  obtain ⟨C, hC, h⟩ := exists_shift_bound v m
  exact ⟨C, hC, fun w => P_map _ hC (fun p => h p.2) w⟩

theorem P_refl (θ : Fin 4 → Label → Label) (m : ℕ) (w : Wd) : P m (reflW θ 0 w) ≤ P m w := by
  have e : P m (reflW θ 0 w) = P m (w.map (reflM θ 0)) := by unfold P reflW; rw [List.map_reverse, List.prod_reverse]
  rw [e]; simpa using P_map (reflM θ 0) zero_le_one (fun p => refl_bound m p.2) w

/-! ## Words near centres -/

theorem Near.length {r : ℝ} {c : Cen} {w : Wd} (h : Near r c w) : w.length = c.length := (List.Forall₂.length_eq h).symm

theorem Near.mono {r r' : ℝ} (hr : r ≤ r') {c : Cen} {w : Wd} (h : Near r c w) : Near r' c w :=
  List.Forall₂.imp (fun _ _ h => ⟨h.1, h.2.trans (closedBall_subset_closedBall hr)⟩) h

theorem Near.append {r : ℝ} {c c' : Cen} {w w' : Wd} (h : Near r c w) (h' : Near r c' w') : Near r (c ++ c') (w ++ w') := List.rel_append h h'

theorem Near.mv {r : ℝ} {c : Cen} {w : Wd} (h : Near r c w) (v : E4) : Near r (mvC v c) (mv v w) := by
  unfold Near mvC Split.mv at *
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine h.imp fun p q h => ⟨h.1, fun x hx => ?_⟩
  have := mem_closedBall_iff_norm.1 (h.2 (shiftT_supp hx))
  refine mem_closedBall_iff_norm.2 ?_
  rwa [← sub_sub, sub_right_comm]

theorem Near.mv' {r r' : ℝ} {c : Cen} {w : Wd} (h : Near r c w) {v : E4} (hv : r + ‖v‖ ≤ r') : Near r' c (Split.mv v w) := by
  unfold Near Split.mv at *
  rw [List.forall₂_map_right_iff]
  refine h.imp fun p q h => ⟨h.1, fun x hx => ?_⟩
  have := mem_closedBall_iff_norm.1 (h.2 (shiftT_supp hx))
  refine mem_closedBall_iff_norm.2 ?_
  calc ‖x - p.2‖ = ‖(x - v - p.2) + v‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ r' := by linarith

theorem Near.refl {r : ℝ} {c : Cen} {w : Wd} (h : Near r c w) (θ : Fin 4 → Label → Label) : Near r (reC θ c) (reflW θ 0 w) := by
  unfold Near reC reflW at *
  rw [List.forall₂_reverse_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine h.imp fun p q h => ⟨by simp only [reflM]; rw [h.1], fun x hx => ?_⟩
  have := mem_closedBall.1 (h.2 (reflT_supp hx))
  rw [mem_closedBall, ← (BoundsSplit.flip 0).dist_map, BoundsSplit.flip_flip]
  exact this

theorem Near.label {r : ℝ} {c : Cen} {w : Wd} (h : Near r c w) {S : Set Label} (hS : ∀ p ∈ c, p.1 ∈ S) : ∀ p ∈ w, p.1 ∈ S := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [h.1]; exact hS _ (by simp)
    · exact ih (fun p hp => hS p (by simp [hp])) p hp

theorem Near.time {r : ℝ} {c : Cen} {w : Wd} (h : Near r c w) {τ : ℝ} (hS : ∀ p ∈ c, τ + r < p.2 0) : ∀ p ∈ w, ∀ x ∈ tsupport p.2, τ < x 0 := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro p hp x hx
    rcases List.mem_cons.1 hp with rfl | hp
    · have h1 := (sub_time _ _).trans (mem_closedBall_iff_norm.1 (h.2 hx))
      have h2 := hS _ (List.mem_cons_self ..)
      linarith [(abs_le.1 h1).1]
    · exact ih (fun p hp => hS p (by simp [hp])) p hp x hx

/-- A word near centres as a tuple. -/
theorem Near.tuple {r : ℝ} {c : Cen} {w : Wd} (h : Near r c w) :
    ∃ f : Fin c.length → Test, w = List.ofFn (fun i => ((c.get i).1, f i)) ∧ In (fun i => (c.get i).2) r f := by
  have hl := h.length
  obtain ⟨-, h⟩ := List.forall₂_iff_get.1 h
  refine ⟨fun i => (w.get (i.cast hl.symm)).2, ?_, fun i => (h i i.2 (by rw [hl]; exact i.2)).2⟩
  refine List.ext_get (by simp [hl]) fun n h1 h2 => ?_
  have h3 : n < c.length := hl ▸ h1
  have := (h n h3 h1).1
  rw [List.get_ofFn]
  exact Prod.ext this rfl

theorem near_ofFn {k : ℕ} {V : Fin k → Label} {y : Fin k → E4} {r : ℝ} {f : Fin k → Test} (h : In y r f) :
    Near r (List.ofFn fun i => (V i, y i)) (List.ofFn fun i => (V i, f i)) := by
  refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
  rw [List.get_ofFn, List.get_ofFn]
  exact ⟨rfl, h _⟩

theorem flip_time (x : E4) : (BoundsSplit.flip 0 x) 0 = -x 0 := by simp [flip_apply]

theorem OC.refl {c : Cen} (h : OC c) (θ : Fin 4 → Label → Label) : OC (reC θ c) := by
  unfold OC reC at *
  rw [List.pairwise_reverse, List.pairwise_map]
  refine h.imp fun {p q} h => ?_
  dsimp only; rw [flip_time, flip_time]; linarith

theorem OC.mv {c : Cen} (h : OC c) (v : E4) : OC (mvC v c) := by
  unfold OC mvC at *
  rw [List.pairwise_map]
  refine h.imp fun {p q} h => ?_
  simp only [PiLp.add_apply]; linarith

theorem OC.append {c c' : Cen} (h : OC c) (h' : OC c') (H : ∀ p ∈ c, ∀ q ∈ c', p.2 0 < q.2 0) : OC (c ++ c') := List.pairwise_append.2 ⟨h, h', H⟩

variable {tr : Trajectory} {R : Renormalization tr}

/-- `LimitBdd` for words. -/
theorem wordBdd (hL : LimitBdd R) (s : Selection R) {c : Cen} (hc : OC c) :
    ∃ r > 0, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w, Near r c w → Ordered w ∧ ‖val s.S w‖ ≤ C * P m w := by
  have hy : (fun i => (c.get i).2) ∈ Later (k := c.length) := fun a b l => List.pairwise_iff_get.1 hc a b l
  obtain ⟨r, hr, m, C, h⟩ := hL s c.length (fun i => (c.get i).1) _ hy
  obtain ⟨r', hr', o⟩ := exists_apart hy
  refine ⟨min r r', lt_min hr hr', m, |C|, abs_nonneg C, fun w hw => ?_⟩
  obtain ⟨f, rfl, hf⟩ := hw.tuple
  refine ⟨tuple_ordered ((hf.mono (min_le_right _ _)).ordered o), ?_⟩
  rw [val_ofFn, P_ofFn]
  exact (h f (hf.mono (min_le_left _ _))).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.prod_nonneg fun _ _ => sn_nonneg _ _))

end Recon.Smooth.TC
