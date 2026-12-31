import TargetReconstruction.Rotation.Rate
import XuGap.OriginalU05OSCompletion851

/-! # The translation kernel and its contraction representation -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

@[simp] lemma flip_time (x : Space) : flip x 3 = -x 3 := by
  simp [flip]; ring

@[simp] lemma flip_zero : flip 0 = 0 := by simp [flip]

@[simp] lemma flip_flip (x : Space) : flip (flip x) = x := by
  unfold flip at *
  have e : (x - (2 * x 3) • axis 3) 3 = -x 3 := flip_time _
  rw [show EuclideanSpace.single (3 : Fin 4) (1 : ℝ) = axis 3 from rfl, e]
  module

@[simp] lemma flip_add (x y : Space) : flip (x + y) = flip x + flip y := by
  simp only [flip, PiLp.add_apply]; module

@[simp] lemma flip_neg (x : Space) : flip (-x) = -flip x := by
  simp only [flip, PiLp.neg_apply]; module

@[simp] lemma flip_sub (x y : Space) : flip (x - y) = flip x - flip y := by
  simp [sub_eq_add_neg]

@[simp] lemma flip_smul (t : ℝ) (x : Space) : flip (t • x) = t • flip x := by
  simp only [flip, PiLp.smul_apply, smul_eq_mul]; module

@[simp] lemma axis_time : axis 3 3 = 1 := by simp [axis]

@[simp] lemma flip_axis : flip (axis 3) = -axis 3 := by
  rw [flip, axis_time, mul_one, two_smul]; change axis 3 - (axis 3 + axis 3) = _; abel

lemma flip_space {μ : Fin 4} (h : μ ≠ 3) : flip (axis μ) = axis μ := by
  simp [flip, axis, Ne.symm h]

abbrev S := {a : Space // 0 ≤ a 3}

def rev (a : S) : S := ⟨-flip a, by simpa using a.2⟩
def plus (a b : S) : S := ⟨a.val + b.val, add_nonneg a.2 b.2⟩
def origin : S := ⟨0, le_rfl⟩

structure Pos (f : Space → ℂ) : Prop where
  sym : ∀ a, 0 ≤ a 3 → f (-flip a) = conj (f a)
  pos : ∀ n (c : Fin n → ℂ) (a : Fin n → Space), (∀ i, 0 ≤ a i 3) →
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * f (a j - flip (a i))).re

def ip (f : Space → ℂ) (x y : S →₀ ℂ) : ℂ :=
  x.sum fun a c => y.sum fun b d => conj c * d * f (b.val - flip a.val)

variable {f : Space → ℂ}

private lemma ip_pos (h : Pos f) (x : S →₀ ℂ) : 0 ≤ (ip f x x).re := by
  let e := x.support.equivFin.symm
  have := h.pos _ (fun i => x (e i)) (fun i => (e i).1.val) fun i => (e i).1.2
  convert this using 2
  rw [ip, Finsupp.sum, ← Finset.sum_coe_sort, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum, ← Finset.sum_coe_sort, ← e.sum_comp]

@[reducible] private def core (h : Pos f) : PreInnerProductSpace.Core ℂ (S →₀ ℂ) where
  inner := ip f
  conj_inner_symm x y := by
    change conj (ip f y x) = ip f x y
    simp only [ip, Finsupp.sum, map_sum, map_mul, conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← h.sym _ (by simp; linarith [a.2, b.2]), flip_sub, flip_flip, neg_sub, mul_comm (y b)]
  re_inner_nonneg := ip_pos h
  add_left x y z := by
    refine Finsupp.sum_add_index' (fun a => by simp) fun a c d => ?_
    simp only [map_add, add_mul, Finsupp.sum_add]
  smul_left x y r := by
    change ip f (r • x) y = conj r * ip f x y
    rw [ip, Finsupp.sum_smul_index' fun a => by simp, ip, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun b _ => ?_
    simp only [smul_eq_mul, map_mul, mul_assoc]

lemma hilbert (h : Pos f) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (v : S → H), DenseRange (Finsupp.linearCombination ℂ v) ∧
      ∀ a b, ⟪v a, v b⟫_ℂ = f (b.val - flip a.val) := by
  obtain ⟨H, ng, ins, cs, R, dr, inn, -⟩ := XuGap.NativeSchwartz.originalU05OSCompletion851 (core h)
  let v (a : S) := R (.single a 1)
  have e : Finsupp.linearCombination ℂ v = R := by
    apply Finsupp.lhom_ext'
    intro a
    ext
    simp [v]
  refine ⟨H, ng, ins, cs, v, e.symm ▸ dr, fun a b => ?_⟩
  unfold v
  rw [inn]
  change ip f _ _ = _
  simp [ip]

lemma sup_bound {ι : Type} [Nonempty ι] (u : ι → ℝ) (h : BddAbove (Set.range u))
    (r : ℝ) (hr : 0 ≤ r) (hu : ∀ i, ∃ j, u i ^ 2 ≤ r * u j) (i : ι) : u i ≤ r := by
  let M := ⨆ j, u j
  by_contra! l
  have m : r < M := l.trans_le (le_ciSup h i)
  have lt : M ≤ √(r * M) := by
    apply ciSup_le
    intro k
    obtain ⟨j, hj⟩ := hu k
    exact Real.le_sqrt_of_sq_le (hj.trans (mul_le_mul_of_nonneg_left (le_ciSup h j) hr))
  nlinarith [Real.sq_sqrt (mul_nonneg hr (hr.trans m.le))]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def lin (v : S → H) (a : S) := Finsupp.linearCombination ℂ (fun b => v (plus b a))

lemma lin_fin (v : S → H) (x : S →₀ ℂ) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (b : Fin n → S), ∀ a, lin v a x = ∑ i, c i • v (plus (b i) a) := by
  let e := x.support.equivFin.symm
  refine ⟨_, fun i => x (e i), fun i => (e i).val, fun a => ?_⟩
  rw [lin, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort, ← e.sum_comp]

lemma lin_zero (v : S → H) : lin v origin = Finsupp.linearCombination ℂ v := by
  simp [lin, plus, origin]

lemma inner_fin {n : ℕ} (v : S → H) (iv : ∀ a b, ⟪v a, v b⟫_ℂ = f (b.val - flip a.val))
    (c d : Fin n → ℂ) (a b : Fin n → S) :
    ⟪∑ i, c i • v (a i), ∑ i, d i • v (b i)⟫_ℂ =
      ∑ i, ∑ j, conj (c i) * d j * f ((b j).val - flip (a i).val) := by
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, iv, mul_assoc, mul_left_comm]

lemma shift_contract (v : S → H) (iv : ∀ a b, ⟪v a, v b⟫_ℂ = f (b.val - flip a.val))
    (bd : ∃ C, ∀ a : S, ‖f (a.val - flip a.val)‖ ≤ C) (x : S →₀ ℂ) (a : S) :
    ‖lin v a x‖ ≤ ‖lin v origin x‖ := by
  letI : Nonempty S := ⟨origin⟩
  obtain ⟨n,c,b,hb⟩ := lin_fin v x
  refine sup_bound (fun s => ‖lin v s x‖) ?_ _ (norm_nonneg _) ?_ a
  · obtain ⟨C,hC⟩ := bd
    refine ⟨∑ i, ‖c i‖ * √C, ?_⟩
    rintro _ ⟨s,rfl⟩
    dsimp only
    rw [hb]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _)
    simpa only [← iv, inner_self_eq_norm_sq_to_K, norm_pow, norm_algebraMap', norm_norm] using hC (plus (b i) s)
  · intro s
    refine ⟨plus s (rev s), ?_⟩
    have e : ⟪lin v s x, lin v s x⟫_ℂ = ⟪lin v origin x, lin v (plus s (rev s)) x⟫_ℂ := by
      simp only [hb, inner_fin v iv, plus, origin, rev, flip_add, add_zero]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 2; abel
    have := norm_inner_le_norm (𝕜 := ℂ) (lin v origin x) (lin v (plus s (rev s)) x)
    simpa only [← e, inner_self_eq_norm_sq_to_K, norm_pow, norm_algebraMap', norm_norm] using this

end
end TargetReconstruction.Rotation.Cone
