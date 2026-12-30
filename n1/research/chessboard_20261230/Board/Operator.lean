import Board.Refine

/-!
# The norm of one field

The operator `K ↦ (W, g) K` on words at positive times has the norm `X`, the rate of growth of the chain of `W` and `g` (`op_le`).
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes ComplexConjugate

noncomputable section
namespace Board

/-! ### Reflected chains -/

theorem refl_later (o : Ops) (t : ℝ) (p : Mark) : reflM (fun _ => o.star) 0 (shiftM (t • e0) p) = shiftM ((-t) • e0) (reflM (fun _ => o.star) 0 p) := by
  have := rf_later o t [p]
  exact List.singleton_injective this

theorem reverse_range (n : ℕ) : (List.range n).reverse = (List.range n).map fun j => n - 1 - j := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem tm_add (e : ℝ) (n j : ℕ) : tm e (n + j) = 2 * n * e + tm e j := by unfold tm; push_cast; ring

theorem slab_add (e : ℝ) (W W' : Label) (g : Test) (n j : ℕ) : slab e W W' g (2 * n + j) = shiftM ((2 * ((2 * n : ℕ) : ℝ) * e) • e0) (slab e W W' g j) := by
  unfold slab
  rw [shiftM_shiftM, tm_add, add_smul]
  have : Even (2 * n + j) ↔ Even j := by rw [Nat.even_add]; simp
  simp only [this]

theorem slabs_add (e : ℝ) (W W' : Label) (g : Test) (n k : ℕ) :
    slabs e W W' g (2 * n + k) = slabs e W W' g (2 * n) ++ later (2 * ((2 * n : ℕ) : ℝ) * e) (slabs e W W' g k) := by
  unfold slabs later
  rw [List.range_add, List.map_append, List.map_map, List.map_map]
  exact congrArg _ (List.map_congr_left fun j _ => slab_add e W W' g n j)

theorem slabs_refl {S : Schwinger} {G : Points} {o : Ops} (hr : ReflectionClauses S G o) (e : ℝ) (W : Label) (g : Test) (n : ℕ) :
    Same G (later (2 * ((2 * n : ℕ) : ℝ) * e) (rf o (slabs e W (o.star W) g (2 * n)))) (slabs e W (o.star W) g (2 * n)) := by
  have e1 : later (2 * ((2 * n : ℕ) : ℝ) * e) (rf o (slabs e W (o.star W) g (2 * n))) = (List.range (2 * n)).map fun j =>
      shiftM ((2 * ((2 * n : ℕ) : ℝ) * e) • e0) (reflM (fun _ => o.star) 0 (slab e W (o.star W) g (2 * n - 1 - j))) := by
    unfold later rf reflW slabs
    rw [List.map_map, ← List.map_reverse, reverse_range, List.map_map, List.map_map]; rfl
  rw [e1]
  unfold Same slabs
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun j hj => ?_
  have hj := List.mem_range.1 hj
  obtain ⟨i, hi⟩ : ∃ i, i + j + 1 = 2 * n := ⟨2 * n - 1 - j, by omega⟩
  have hi' : 2 * n - 1 - j = i := by omega
  have par : Even i ↔ ¬ Even j := by
    have : Even (i + j + 1) := by rw [hi]; exact even_two_mul n
    rw [Nat.even_add_one, Nat.even_add] at this
    tauto
  have time : 2 * ((2 * n : ℕ) : ℝ) * e + -tm e i = tm e j := by rw [← hi]; unfold tm; push_cast; ring
  rw [hi']
  unfold slab
  rw [refl_later, shiftM_shiftM, ← add_smul, time]
  by_cases h : Even j
  · rw [if_neg (par.not.2 (not_not.2 h)), if_pos h]
    exact ⟨rfl, by show o.star W - o.star W ∈ _; rw [sub_self]; exact zero_mem _⟩
  · rw [if_pos (par.2 h), if_neg h]
    refine ⟨?_, hr.star_star W⟩
    show shiftT _ g = shiftT _ (reflT 0 (reflT 0 g)); rw [reflT_reflT]

/-! ### The operator -/

section op
variable {e : ℝ} {W : Label} {g : Test} {b : E4}

theorem slabs_positive {W' : Label} (he : 0 < e) (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0) (hc : HasCompactSupport g) (n : ℕ) {w : Wd}
    (hw : Positive w) : Positive (slabs e W W' g n ++ later (2 * n * e) w) := by
  obtain ⟨δ, h0, h1⟩ := exists_gap hw.1
  have gap := chain_gap (W := W) (W' := W') he hg hb (u := []) (min_le_left _ _) (h1.mono (min_le_right (e / 4) δ)) (by simp) hw.2 n
  have t0 : (0 : ℝ) ≤ 2 * n * e := by positivity
  refine ⟨gap.ordered (lt_min (by linarith) h0) fun p hp => ?_, fun p hp x hx => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · have hp : p ∈ slabs e W W' g n := by simpa using hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp; exact slab_compact hc j
    · exact (later_ordered hw.1).1 p hp
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      have h1 := slab_time hg hb j x hx
      have h3 : (0 : ℝ) ≤ e * j := by positivity
      unfold tm at h1; linarith [h1.1]
    · exact (later_positive t0 hw).2 p hp x hx

/-- The word `w` after the field `(W, g)` at time `e`. -/
def opW (e : ℝ) (W : Label) (g : Test) (w : Wd) : Wd := shiftM (e • e0) (W, g) :: later (2 * e) w

theorem opW_positive (he : 0 < e) (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0) (hc : HasCompactSupport g) {w : Wd}
    (hw : Positive w) : Positive (opW e W g w) := by
  have h2 : (0 : ℝ) ≤ 2 * e := by linarith
  have hl := later_positive h2 hw
  have h1 : ∀ x ∈ tsupport (shiftT (e • e0) g), 3 / 4 * e ≤ x 0 ∧ x 0 ≤ 5 / 4 * e := fun x hx => by
    have := abs_le.1 (hg _ (shiftT_supp hx) 0)
    rw [PiLp.sub_apply, e0_apply, if_pos rfl, hb] at this
    constructor <;> linarith [this.1, this.2]
  refine ⟨⟨fun p hp => ?_, List.pairwise_cons.2 ⟨fun q hq x hx y hy => ?_, hl.1.2⟩⟩, fun p hp x hx => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact compact_shift hc _
    · exact hl.1.1 p hp
  · obtain ⟨r, hr, z, hz, e1⟩ := later_supp hq hy
    linarith [(h1 x hx).2, hw.2 r hr z hz]
  · rcases List.mem_cons.1 hp with rfl | hp
    · linarith [(h1 x hx).1]
    · exact hl.2 p hp x hx

variable {P : Programme} (s : Selection P.R) {G : Points} {o : Ops} (h : PointClauses s.S G o) (hr : ReflectionClauses s.S G o) (ht : TranslationClause G)
include h ht

theorem ip_op (he : 0 < e) (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0) (hc : HasCompactSupport g) (i j : Pos) :
    ip s o (opW e W g i.1) (opW e W g j.1) = ip s o i.1 (slabs e W (o.star W) g 2 ++ later (2 * ((2 : ℕ) : ℝ) * e) j.1) := by
  have o1 : Ordered (rf o i.1 ++ (slabs e W (o.star W) g 2 ++ later (2 * ((2 : ℕ) : ℝ) * e) j.1)) := join_ordered i.2 (slabs_positive he hg hb hc 2 j.2)
  have e2 : slabs e W (o.star W) g 2 = [shiftM (e • e0) (o.star W, reflT 0 g), shiftM ((3 * e) • e0) (W, g)] := by
    have : List.range 2 = [0, 1] := rfl
    unfold slabs slab
    rw [this, List.map_cons, List.map_cons, List.map_nil]
    have t0 : tm e 0 = e := by unfold tm; simp
    have t1 : tm e 1 = 3 * e := by unfold tm; push_cast; ring
    rw [t0, t1, if_pos (by decide), if_neg (by decide)]
  have e1 : later (-(2 * e)) (rf o i.1 ++ (slabs e W (o.star W) g 2 ++ later (2 * ((2 : ℕ) : ℝ) * e) j.1)) = rf o (opW e W g i.1) ++ opW e W g j.1 := by
    have a1 : rf o (opW e W g i.1) = later (-(2 * e)) (rf o i.1) ++ [shiftM ((-e) • e0) (o.star W, reflT 0 g)] := by
      unfold opW
      rw [show shiftM (e • e0) (W, g) :: later (2 * e) i.1 = [shiftM (e • e0) (W, g)] ++ later (2 * e) i.1 from rfl, rf_append, rf_later]
      refine congrArg _ ?_
      exact congrArg (fun p => [p]) (refl_later o e (W, g))
    rw [a1, later_append, later_append, later_later, e2, List.append_assoc]
    refine congrArg _ ?_
    show shiftM _ (shiftM _ _) :: shiftM _ (shiftM _ _) :: later _ j.1 = shiftM _ _ :: shiftM _ _ :: later _ _
    rw [shiftM_shiftM, shiftM_shiftM, ← add_smul, ← add_smul, show -(2 * e) + e = -e by ring, show -(2 * e) + 3 * e = e by ring,
      show -(2 * e) + 2 * ((2 : ℕ) : ℝ) * e = 2 * e by push_cast; ring]
  unfold ip
  rw [← e1]
  exact val_shift h ht o1 _ (later_ordered o1)

include hr

theorem ip_chain (he : 0 < e) (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0) (hc : HasCompactSupport g) (n : ℕ) (i j : Pos) :
    ip s o (slabs e W (o.star W) g (2 * n) ++ later (2 * ((2 * n : ℕ) : ℝ) * e) i.1) (slabs e W (o.star W) g (2 * n) ++ later (2 * ((2 * n : ℕ) : ℝ) * e) j.1) =
      ip s o i.1 (slabs e W (o.star W) g (2 * (2 * n)) ++ later (2 * ((2 * (2 * n) : ℕ) : ℝ) * e) j.1) := by
  set T : ℝ := 2 * ((2 * n : ℕ) : ℝ) * e with hTd
  have pi := slabs_positive (W := W) (W' := o.star W) he hg hb hc (2 * n) i.2
  have pj := slabs_positive (W := W) (W' := o.star W) he hg hb hc (2 * n) j.2
  have o1 := join_ordered (o := o) pi pj
  have T2 : 2 * ((2 * (2 * n) : ℕ) : ℝ) * e = T + T := by rw [hTd]; push_cast; ring
  have e1 : later T (rf o (slabs e W (o.star W) g (2 * n) ++ later T i.1) ++ (slabs e W (o.star W) g (2 * n) ++ later T j.1)) =
      rf o i.1 ++ (later T (rf o (slabs e W (o.star W) g (2 * n))) ++ (later T (slabs e W (o.star W) g (2 * n)) ++ later (T + T) j.1)) := by
    rw [rf_append, rf_later, later_append, later_append, later_append, later_later, later_later, add_neg_cancel, later_zero, List.append_assoc]
  have e2 : slabs e W (o.star W) g (2 * (2 * n)) = slabs e W (o.star W) g (2 * n) ++ later T (slabs e W (o.star W) g (2 * n)) := by
    rw [two_mul (2 * n), slabs_add]
  unfold ip
  rw [T2, e2, List.append_assoc]
  have o2 := later_ordered (t := T) o1
  have v1 : val s.S _ = _ := val_shift h ht o1 _ o2
  have same : Same G (later T (rf o (slabs e W (o.star W) g (2 * n) ++ later T i.1) ++ (slabs e W (o.star W) g (2 * n) ++ later T j.1)))
      (rf o i.1 ++ (slabs e W (o.star W) g (2 * n) ++ (later T (slabs e W (o.star W) g (2 * n)) ++ later (T + T) j.1))) := by
    rw [e1]
    have rfl' : ∀ w : Wd, Same G w w := fun w => List.forall₂_same.2 fun p _ => ⟨rfl, by rw [sub_self]; exact zero_mem _⟩
    exact List.rel_append (rfl' _) (List.rel_append (slabs_refl hr e W g n) (rfl' _))
  rw [(val_same s h same o2).2]
  exact v1.symm

/-- **The norm of one field.** -/
theorem op_le (he : 0 < e) (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0) (hc : HasCompactSupport g) {X : ℝ}
    (H : ∀ u v : Wd, Ordered (u ++ v) → (∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0) → (∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0) →
      Bd X fun k => val s.S (u ++ slabs e W (o.star W) g k ++ later (2 * k * e) v)) (x : Pos →₀ ℂ) :
    (IP s o (x.mapDomain fun w => ⟨opW e W g w.1, opW_positive he hg hb hc w.2⟩) (x.mapDomain fun w => ⟨opW e W g w.1, opW_positive he hg hb hc w.2⟩)).re ≤
      X ^ 2 * (IP s o x x).re := by
  let φ : ℕ → Pos → Pos := fun n w => ⟨_, slabs_positive (W := W) (W' := o.star W) he hg hb hc (2 * n) w.2⟩
  have e1 : IP s o (x.mapDomain fun w => ⟨opW e W g w.1, opW_positive he hg hb hc w.2⟩) (x.mapDomain fun w => ⟨opW e W g w.1, opW_positive he hg hb hc w.2⟩) =
      IP s o x (x.mapDomain (φ 1)) := by
    have := IP_map s (o := o) id (φ 1) x x
    rw [Finsupp.mapDomain_id] at this
    rw [this, IP_map]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg _ (ip_op s h ht he hg hb hc i j)
  rw [e1]
  refine iterate s h hr φ (fun i j => ?_) (fun n i j => ip_chain s h hr ht he hg hb hc n i j) (sq_nonneg X) (fun i j => ?_) x ?_
  · show ip s o i.1 (slabs e W (o.star W) g (2 * 0) ++ later (2 * ((2 * 0 : ℕ) : ℝ) * e) j.1) = _
    have : 2 * ((2 * 0 : ℕ) : ℝ) * e = 0 := by simp
    rw [this, later_zero]; rfl
  · obtain ⟨B, hB⟩ := H (rf o i.1) j.1 (join_ordered i.2 j.2) (fun p hp x hx => by
      obtain ⟨r, hr, z, hz, e2⟩ := rf_supp hp hx
      linarith [i.2.2 r hr z hz]) j.2.2
    refine ⟨B, fun n => ?_⟩
    rw [← pow_mul]
    refine le_trans (le_of_eq ?_) (hB (2 * n))
    show ‖val s.S (rf o i.1 ++ (slabs e W (o.star W) g (2 * n) ++ later (2 * ((2 * n : ℕ) : ℝ) * e) j.1))‖ = _
    beta_reduce
    rw [List.append_assoc]
  · rw [← e1]; exact IP_nonneg s hr _

end op
end Board
