import TargetReconstruction.Recursion.Sequences

/-! From the step estimates to bounds uniform in the depth and the maps. -/

open Finset
namespace TargetReconstruction.Recursion

universe u

/-- All choices over which the constants must be uniform. -/
structure bd_Data {ι : Type} [DecidableEq ι] (A : Schedule ι) where
  N : ℕ
  X : Maps.{u} ι
  refs : ∀ I : Finset ι, I.Nonempty → A.r I ≤ N
  b : X.Bounded A N
  start : ∀ I : Finset ι, X.V (A.r I) I
  small : ∀ I : Finset ι, I.Nonempty → ‖start I‖ ≤ A.c₀
  Y : X.Solution A N start

variable {ι : Type} [DecidableEq ι] {A : Schedule ι} {I : Finset ι}

/-- The levels where the downward and upward recurrences apply. -/
def bd_open (A : Schedule ι) (I : Finset ι) (d : bd_Data A) (s : ℕ) := A.r I ≤ s ∧ s < d.N

/-- The levels where both coordinates are controlled. -/
def bd_high (A : Schedule ι) (I : Finset ι) (d : bd_Data A) (s : ℕ) := A.r I ≤ s ∧ s ≤ d.N

/-- The four estimates at one label set, each with arbitrarily small loss. -/
structure bd_Est (A : Schedule ι) (I : Finset ι) : Prop where
  G : bd_Bound A (fun (d : bd_Data.{u} A) s => s ≤ d.N) (fun d s => ‖d.Y.G s I‖) (A.e I)
  Q : bd_Bound A (bd_high.{u} A I) (fun d s => ‖d.Y.Q s I‖) (A.e I)
  v : bd_Bound A (bd_high.{u} A I) (fun d s => ‖d.Y.v s I‖) (A.e I)
  z : bd_Bound A (bd_open.{u} A I) (fun d s => ‖d.Y.z s I‖) (A.e I)

/-- Each part misses a label belonging to another part. -/
lemma bd_proper (π : Finpartition I) (hp : 2 ≤ #π.parts) {J} (hj : J ∈ π.parts) : J ⊂ I := by
  obtain ⟨B, hb, hne⟩ := exists_mem_ne hp J
  obtain ⟨i, hi⟩ := π.nonempty_of_mem_parts hb
  exact (ssubset_iff_of_subset (π.subset hj)).2
    ⟨i, π.subset hb hi, fun h => hne (π.eq_of_mem_parts hb hj hi h)⟩

/-- The weight is additive over a partition. -/
lemma bd_weight (A : Schedule ι) (π : Finpartition I) : ∑ J ∈ π.parts, A.e J = A.e I := by
  have h := congrArg (fun t : Finset ι => ∑ i ∈ t, (A.Δ i - 4)) π.biUnion_parts
  rw [sum_biUnion π.supIndep.pairwiseDisjoint] at h
  exact h

/-- The subtraction in the downward pass puts the remainder in the kernel. -/
lemma bd_zero (hi : I.Nonempty) (d : bd_Data A) {s : ℕ} (hr : A.r I ≤ s) (hn : s ≤ d.N) :
    d.X.S s I (d.Y.Q s I) = 0 := by
  rcases hn.eq_or_lt with rfl | ht
  · rw [d.Y.Q_top I hi, map_zero]
  rw [d.Y.Q_eq I hi s hr ht, map_sub, d.b.read_lift I hi s hr ht.le,
    d.Y.z_eq I hi s hr ht, sub_self]

variable (a : A.Admissible)
include a

/-- Every partition in the product estimate uses only smaller label sets. -/
lemma bd_nonlinear (hi : I.Nonempty) (ih : ∀ J, J ⊂ I → J.Nonempty → bd_Est.{u} A J) :
    bd_Bound A (fun (d : bd_Data.{u} A) s => s < d.N)
      (fun d s => ‖d.X.P s I (d.Y.G (s+1))‖) (A.e I) := by
  let U := fun (d : bd_Data.{u} A) (s : ℕ) => s < d.N
  have hp : bd_Bound A U (fun _ s => A.p s) 0 :=
    bd_growth a (fun s => zero_le_one.trans (a.one_le_p s)) a.p_growth
  let F := fun (π : Finpartition I) (d : bd_Data.{u} A) (s : ℕ) =>
    A.p s ^ (#π.parts - 1) * ∏ J ∈ π.parts, ‖d.Y.G (s+1) J‖
  have term (π : Finpartition I) (hπ : 2 ≤ #π.parts) : bd_Bound A U (F π) (A.e I) := by
    have h := bd_prod (U := U) a π.parts (fun J d s => ‖d.Y.G (s+1) J‖) A.e
      (fun J hj => (ih J (bd_proper π hπ hj) (π.nonempty_of_mem_parts hj)).G.bd_shift a
        (fun _ _ hs => hs))
    rw [bd_weight] at h
    exact (hp.bd_pow a _).bd_scale a h
  have h := bd_sum (U := U) (x := A.e I) (univ.filter fun π : Finpartition I => 2 ≤ #π.parts)
    F (fun π hπ => term π (mem_filter.mp hπ).2)
  exact h.bd_le (fun _ _ => norm_nonneg _) fun d s hs => ⟨hs, d.b.product I hi s hs _⟩

/-- The two projection factors and the kernel bound give the scalar contraction. -/
lemma bd_remainder (hi : I.Nonempty)
    (p : bd_Bound A (bd_open.{u} A I) (fun d s => ‖d.X.P s I (d.Y.G (s+1))‖) (A.e I)) :
    bd_Bound A (bd_high.{u} A I) (fun d s => ‖d.Y.Q s I‖) (A.e I) := by
  have k : bd_Bound A (bd_open.{u} A I) (fun _ s => A.k s) 0 :=
    bd_growth a (fun s => zero_le_one.trans (a.one_le_k s)) a.k_growth
  have force := ((bd_const a zero_le_one).bd_add (k.bd_pow a 2)).bd_scale a p
  refine bd_down (N := fun d : bd_Data.{u} A => d.N) a hi force (fun _ _ => norm_nonneg _)
    (fun d => by rw [d.Y.Q_top I hi, norm_zero]) ?_
  intro d s hr hn
  let t := d.X.T s I (d.Y.Q (s+1) I)
  let n := d.X.P s I (d.Y.G (s+1))
  have hk := zero_le_one.trans (a.one_le_k s)
  have hT := d.b.kernel I hi s hr hn _ (bd_zero hi d (Nat.le_succ_of_le hr) hn)
  rw [d.Y.Q_eq I hi s hr hn, d.Y.z_eq I hi s hr hn]
  calc
    _ ≤ ‖t+n‖ + A.k s * (A.k s * ‖t+n‖) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl ((d.b.lift_le I hi s hr hn.le _).trans
        (mul_le_mul_of_nonneg_left (d.b.read_le I hi s hr hn.le _) hk)))
    _ = (1 + A.k s ^ 2) * ‖t+n‖ := by ring
    _ ≤ (1 + A.k s ^ 2) * (A.k s * A.L (s+1) ^ (-1 - A.e I) *
          ‖d.Y.Q (s+1) I‖ + ‖n‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le t n).trans (add_le_add hT le_rfl)) (by positivity)
    _ = _ := by unfold n; ring

/-- The reading is bounded by the shifted remainder and the nonlinear term. -/
lemma bd_reading (hi : I.Nonempty)
    (p : bd_Bound A (bd_open.{u} A I) (fun d s => ‖d.X.P s I (d.Y.G (s+1))‖) (A.e I))
    (q : bd_Bound A (bd_high.{u} A I) (fun d s => ‖d.Y.Q s I‖) (A.e I)) :
    bd_Bound A (bd_open.{u} A I) (fun d s => ‖d.Y.z s I‖) (A.e I) := by
  have k : bd_Bound A (bd_open.{u} A I) (fun _ s => A.k s) 0 :=
    bd_growth a (fun s => zero_le_one.trans (a.one_le_k s)) a.k_growth
  have q' := q.bd_shift a (W := bd_open A I) (fun _ _ h => ⟨Nat.le_succ_of_le h.1, h.2⟩)
  have t := (k.bd_scale a (bd_ratioPow a (-1 - A.e I))).bd_scale a q'
  apply (k.bd_scale a (t.bd_add p)).bd_le (fun _ _ => norm_nonneg _)
  rintro d s ⟨hr, hn⟩
  refine ⟨⟨hr, hn⟩, ?_⟩
  rw [d.Y.z_eq I hi s hr hn]
  exact (d.b.read_le I hi s hr hn.le _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (d.b.kernel I hi s hr hn _
      (bd_zero hi d (Nat.le_succ_of_le hr) hn)) le_rfl)) (zero_le_one.trans (a.one_le_k s)))


/-- Extend the estimate down through the finitely many unrestricted steps. -/
lemma bd_low (hi : I.Nonempty)
    (p : bd_Bound A (fun (d : bd_Data.{u} A) s => s < d.N)
      (fun d s => ‖d.X.P s I (d.Y.G (s+1))‖) (A.e I))
    (g : bd_Bound A (bd_high.{u} A I) (fun d s => ‖d.Y.G s I‖) (A.e I)) :
    bd_Bound A (fun (d : bd_Data.{u} A) s => s ≤ d.N) (fun d s => ‖d.Y.G s I‖) (A.e I) := by
  have tail (t : ℕ) (ht : t ≤ A.r I) :
      bd_Bound A (fun (d : bd_Data.{u} A) s => t ≤ s ∧ s ≤ d.N)
        (fun d s => ‖d.Y.G s I‖) (A.e I) := by
    induction ht using Nat.decreasingInduction with
    | self => exact g
    | of_succ t ht ih =>
      let U := fun (d : bd_Data.{u} A) (s : ℕ) => s = t ∧ s < d.N
      have nextG := ih.bd_shift a (W := U) (fun d s hs => ⟨Nat.succ_le_succ hs.1.ge, hs.2⟩)
      have nextP := p.bd_le p.nn (W := U) (fun _ _ h => ⟨h.2, le_rfl⟩)
      have step := ((bd_const a (abs_nonneg (A.K t))).bd_scale a nextG).bd_add nextP
      refine ⟨g.nn, fun δ hδ => ?_⟩
      obtain ⟨B, b, hb⟩ := ih.get δ hδ
      obtain ⟨C, c, hc⟩ := step.get δ hδ
      refine ⟨B+C, add_nonneg b c, fun d s hs => ?_⟩
      have hm := (Real.rpow_pos_of_pos (bd_pos a s) (A.e I + δ)).le
      rcases hs.1.eq_or_lt with rfl | hlt
      · have hn := ht.trans_le (d.refs I hi)
        refine le_trans ?_ ((hc d _ ⟨rfl, hn⟩).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left b) hm))
        rw [d.Y.G_low I hi _ ht hn]
        exact (norm_add_le _ _).trans (add_le_add ((d.b.general I hi _ ht hn _).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) le_rfl)
      exact (hb d s ⟨hlt, hs.2⟩).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right c) hm)
  exact (tail 0 (Nat.zero_le _)).bd_le g.nn fun _ _ hn => ⟨⟨Nat.zero_le _, hn⟩, le_rfl⟩

/-- Induct on the label set, retaining all positive losses for the proper subsets. -/
lemma bd_induct (I : Finset ι) : I.Nonempty → bd_Est.{u} A I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro hi
    have p := bd_nonlinear a hi ih
    have p' := p.bd_le p.nn (W := bd_open A I) (fun _ _ h => ⟨h.2, le_rfl⟩)
    have q := bd_remainder a hi p'
    have z := bd_reading a hi p' q
    have v : bd_Bound A (bd_high.{u} A I) (fun d s => ‖d.Y.v s I‖) (A.e I) := by
      refine bd_up (N := fun d : bd_Data.{u} A => d.N) a hi z (fun _ _ => norm_nonneg _) ?_ ?_
      · intro d
        rw [d.Y.v_start I hi]
        exact d.small I hi
      intro d s hr hn
      rw [d.Y.v_succ I hi s hr hn]
      have hh := zero_le_one.trans (a.one_le_h s)
      have hl := bd_L a s
      exact (d.b.inverse_le I hi s hr hn _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity))
    have k : bd_Bound A (bd_high.{u} A I) (fun _ s => A.k s) 0 :=
      bd_growth a (fun s => zero_le_one.trans (a.one_le_k s)) a.k_growth
    refine ⟨bd_low a hi p ?_, q, v, z⟩
    apply (q.bd_add (k.bd_scale a v)).bd_le (fun _ _ => norm_nonneg _)
    rintro d s ⟨hr, hn⟩
    refine ⟨⟨hr, hn⟩, ?_⟩
    rw [d.Y.G_eq I hi s hr hn]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (d.b.lift_le I hi s hr hn _))

/-- Increasing a constant preserves the bound at every scale. -/
lemma bd_raise {B C t x : ℝ} {s : ℕ} (h : t ≤ B * A.M s ^ x) (h' : B ≤ C) :
    t ≤ C * A.M s ^ x :=
  h.trans (mul_le_mul_of_nonneg_right h' (Real.rpow_pos_of_pos (bd_pos a s) _).le)

omit a in
/-- A finite index set admits one upper bound for all chosen constants. -/
lemma bd_uniform {α : Type} [Finite α] (P : α → ℝ → Prop)
    (h : ∀ i, ∃ c, P i c) : ∃ C, ∀ i, ∃ c, P i c ∧ c ≤ (C : ℝ) := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, fun i => ⟨c i, hc i, hC (Set.mem_range_self i)⟩⟩

omit a in
/-- A single schedule constant bounds all four families for every depth and solution. -/
theorem sourceRecursion : SourceRecursion.{u} := by
  intro ι _ _ A a ε he _
  let T := {I : Finset ι // I.Nonempty}
  have estimates (i : T) := bd_induct.{u} a i.val i.property
  obtain ⟨G, hG⟩ := bd_uniform _ (fun i : T => (estimates i).G.get ε he)
  obtain ⟨Q, hQ⟩ := bd_uniform _ (fun i : T => (estimates i).Q.get ε he)
  obtain ⟨V, hV⟩ := bd_uniform _ (fun i : T => (estimates i).v.get ε he)
  obtain ⟨Z, hZ⟩ := bd_uniform _ (fun i : T => (estimates i).z.get ε he)
  refine ⟨max (max G Q) (max V Z), ?_⟩
  intro N X refs b start small Y I hi s hn
  let d : bd_Data A := ⟨N, X, refs, b, start, small, Y⟩
  obtain ⟨_, ⟨_, g⟩, cg⟩ := hG ⟨I, hi⟩
  obtain ⟨_, ⟨_, q⟩, cq⟩ := hQ ⟨I, hi⟩
  obtain ⟨_, ⟨_, v⟩, cv⟩ := hV ⟨I, hi⟩
  obtain ⟨_, ⟨_, z⟩, cz⟩ := hZ ⟨I, hi⟩
  exact ⟨bd_raise a (g d s hn) (cg.trans (le_max_of_le_left (le_max_left ..))),
    fun hr => ⟨bd_raise a (q d s ⟨hr, hn⟩) (cq.trans (le_max_of_le_left (le_max_right ..))),
      bd_raise a (v d s ⟨hr, hn⟩) (cv.trans (le_max_of_le_right (le_max_left ..)))⟩,
    fun hr ht => bd_raise a (z d s ⟨hr, ht⟩) (cz.trans (le_max_of_le_right (le_max_right ..)))⟩

example : SourceRecursion.{u} := sourceRecursion.{u}

#print axioms sourceRecursion

end TargetReconstruction.Recursion
