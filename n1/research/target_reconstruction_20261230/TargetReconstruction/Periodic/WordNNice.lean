import TargetReconstruction.Periodic.Nodes

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


abbrev Index := Fin 4 → ℤ

def vec (D : ℝ) (n : Index) : Space := D • (WithLp.toLp 2 fun j => (n j : ℝ))

theorem vec_apply (D : ℝ) (n : Index) (j : Fin 4) : vec D n j = D * n j := rfl

theorem vec_zero (D : ℝ) : vec D 0 = 0 := by ext; simp [vec_apply]

theorem vec_add (D : ℝ) (n m : Index) : vec D (n + m) = vec D n + vec D m := by
  ext; simp [vec_apply, mul_add]

theorem vec_sub (D : ℝ) (n m : Index) : vec D (n - m) = vec D n - vec D m := by
  ext; simp [vec_apply, mul_sub]

variable {α β : Type} {D δ : ℝ}

theorem compact_box {f : Test} (h : ∀ x ∈ tsupport f, ∀ j, |x j| ≤ D) :
    HasCompactSupport f := by
  refine (isCompact_closedBall (0 : Space) (Real.sqrt (∑ _ : Fin 4, D^2))).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h x hx j) _)

theorem nice_map {w : Word α} (hw : Nice D δ w) (F : α × Test → β × Test)
    (hf : ∀ e, tsupport (F e).2 ⊆ tsupport e.2) : Nice D δ (w.map F) where
  inside := by
    simp only [List.forall_mem_map]
    exact fun e he x hx => hw.inside e he x (hf e hx)
  sep := List.pairwise_map.mpr (hw.sep.imp fun {a b} h x hx y hy =>
    h x (hf a hx) y (hf b hy))

theorem nice_perm {w w' : Word α} (hw : Nice D δ w) (hp : w.Perm w') : Nice D δ w' where
  inside := fun e he => hw.inside e (hp.mem_iff.mpr he)
  sep := (hp.pairwise_iff (fun h x hx y hy => by rw [norm_sub_rev]; exact h y hy x hx)).mp hw.sep

theorem nice_slot {u w : Word α} {a b : α × Test} (hw : Nice D δ (u ++ a :: w))
    (h : tsupport b.2 ⊆ tsupport a.2) : Nice D δ (u ++ b :: w) := by
  have hi := hw.inside
  have hs := hw.sep
  simp only [List.forall_mem_append, List.forall_mem_cons] at hi
  simp only [List.pairwise_append, List.pairwise_cons, List.forall_mem_cons] at hs
  constructor
  · simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨hi.1, fun x hx => hi.2.1 x (h hx), hi.2.2⟩
  · simp only [List.pairwise_append, List.pairwise_cons, List.forall_mem_cons]
    exact ⟨hs.1, ⟨fun e he x hx => hs.2.1.1 e he x (h hx), hs.2.1.2⟩,
      fun e he => ⟨fun x hx y hy => (hs.2.2 e he).1 x hx y (h hy), (hs.2.2 e he).2⟩⟩

theorem nice_join {a b : Word α} {μ : Fin 4} (hδ : 0 < δ)
    (ha : Nice D δ a) (hb : Nice D δ b)
    (ha' : ∀ e ∈ a, ∀ x ∈ tsupport e.2, x μ ≤ -δ)
    (hb' : ∀ e ∈ b, ∀ x ∈ tsupport e.2, δ ≤ x μ) : Nice D δ (a ++ b) where
  inside := by simp only [List.forall_mem_append]; exact ⟨ha.inside,hb.inside⟩
  sep := by
    refine List.pairwise_append.mpr ⟨ha.sep, hb.sep, fun e he f hf x hx y hy => ?_⟩
    refine le_trans ?_ (PiLp.norm_apply_le (x-y) μ)
    rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]
    right; linarith [ha' e he x hx, hb' f hf y hy]

variable {V : Type}

theorem apart (hδ : 0 < δ) {w : Word V} (hw : Nice D δ w) : Apart D δ w := by
  refine ⟨fun e he => compact_box (hw.inside e he), hw.sep.imp_of_mem ?_⟩
  intro a b ha hb h x hx y hy n
  change δ ≤ ‖x - y - vec D n‖
  by_cases hn : n = 0
  · rw [hn, vec_zero, sub_zero]; exact h x hx y hy
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have h1 := abs_le.mp (hw.inside a ha x hx j)
  have h2 := abs_le.mp (hw.inside b hb y hy j)
  have hd : 0 ≤ D := by linarith
  refine le_trans ?_ (PiLp.norm_apply_le (x-y-vec D n) j)
  rw [PiLp.sub_apply, PiLp.sub_apply, vec_apply, Real.norm_eq_abs, le_abs]
  change n j ≠ 0 at hj
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · left
    have : (n j : ℝ) ≤ -1 := by exact_mod_cast (show n j ≤ -1 by omega)
    nlinarith
  · right
    have : (1 : ℝ) ≤ n j := by exact_mod_cast (show 1 ≤ n j by omega)
    nlinarith

theorem sep (hδ : 0 < δ) {w : Word V} (hw : Nice D δ w) : Separate D w :=
  ⟨δ,hδ,apart hδ hw⟩

theorem shift_supp {a : Space} {f : Test} {x : Space} (hx : x ∈ tsupport (shift a f)) :
    x - a ∈ tsupport f :=
  tsupport_comp_subset_preimage f (f := fun x => x - a) (by fun_prop) hx

theorem compact_shift (a : Space) {f : Test} (h : HasCompactSupport f) :
    HasCompactSupport (shift a f) := by
  refine (h.isCompact.image (continuous_id.add (continuous_const (y := a)))).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => ⟨x-a, shift_supp hx, ?_⟩
  exact sub_add_cancel _ _

theorem sep_slot {u w : Word V} {v v' : V} {f : Test} (n : Index)
    (h : Separate D (u ++ (v,f) :: w)) : Separate D (u ++ (v',shift (vec D n) f) :: w) := by
  obtain ⟨ε,hε,hc,hs⟩ := h
  refine ⟨ε,hε,?_,?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons] at hc ⊢
    exact ⟨hc.1,compact_shift _ hc.2.1,hc.2.2⟩
  · simp only [List.pairwise_append, List.pairwise_cons, List.forall_mem_cons] at hs ⊢
    refine ⟨hs.1, ⟨?_, hs.2.1.2⟩, fun e he => ⟨?_, (hs.2.2 e he).2⟩⟩
    · intro e he x hx y hy m
      have ht := hs.2.1.1 e he _ (shift_supp hx) y hy (m-n)
      change ε ≤ ‖x - vec D n - y - vec D (m-n)‖ at ht
      change ε ≤ ‖x - y - vec D m‖
      rw [vec_sub, show x - vec D n - y - (vec D m - vec D n) = x-y-vec D m by abel] at ht
      exact ht
    · intro x hx y hy m
      have ht := (hs.2.2 e he).1 x hx _ (shift_supp hy) (m+n)
      change ε ≤ ‖x - (y - vec D n) - vec D (m+n)‖ at ht
      change ε ≤ ‖x - y - vec D m‖
      rw [vec_add, show x - (y - vec D n) - (vec D m + vec D n) = x-y-vec D m by abel] at ht
      exact ht

theorem sep_label {u w : Word V} {v v' : V} {f : Test}
    (h : Separate D (u ++ (v,f) :: w)) : Separate D (u ++ (v',f) :: w) := by
  simpa [vec_zero, show shift 0 f = f by ext; simp [shift_apply]] using sep_slot (v' := v') 0 h

end WordN
end
end TargetReconstruction.Periodic
