import Paper.OrderedCumulants
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Removing a retained level in Step 14

This implements the scalar summation in Products (9) and the passage from
fixed retained levels to full moments. Here `b s` stands for
`M_{0,s}^(-1/20)` and `t` indexes the last common level. The bound at
each common level is `C b(s)^18 b(t)/b(s)`, and that at each omitted
level is `C b(s)^18`. Only eventual estimates in the microscopic depth
are needed, and the depth of onset may depend on the retained level.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.OrderedCumulants
open Finset Filter
open scoped Topology

/-- The scalar losses at all common and omitted levels together. Finite
subsets allow a different starting level for each observing window. -/
theorem scalar_sum (b : ℕ → ℝ) (hb : ∀ s, 0 < b s) (hm : Antitone b)
    (hs : Summable fun s => b s ^ 17) (C : ℝ) (hC : 0 ≤ C)
    (t : ℕ) (D : Finset ℕ) (R : ℕ → ℂ)
    (h : ∀ s ∈ D, ‖R s‖ ≤ C * b s ^ 18 * (if s ≤ t then b t / b s else 1)) :
    ‖∑ s ∈ D, R s‖ ≤ C * b t * ∑' s, b s ^ 17 := by
  refine (norm_sum_le _ _).trans ?_
  have hst : ∀ s ∈ D, ‖R s‖ ≤ C * b t * b s ^ 17 := by
    intro s hsd
    refine (h s hsd).trans ?_
    have h0 := hb s
    rw [show (18 : ℕ) = 17 + 1 from rfl, pow_succ]
    by_cases hle : s ≤ t
    · rw [if_pos hle, mul_assoc, mul_assoc, mul_div_cancel₀ _ h0.ne', mul_comm (b s ^ 17), mul_assoc]
    · rw [if_neg hle, mul_one, mul_assoc C (b t), mul_comm (b t)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm (le_of_not_ge hle))
        (pow_nonneg h0.le 17)) hC
  refine (sum_le_sum hst).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum D (fun s _ => pow_nonneg (hb s).le _)) (mul_nonneg hC (hb t).le)

/-- Finite windows give a limit for the physical coefficient, even when
the comparison is available only on a different tail for each window. -/
theorem retained_limit (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ)
    (b : ℕ → ℝ) (hb : ∀ s, 0 < b s) (hm : Antitone b)
    (hs : Summable fun s => b s ^ 17) (hz : Tendsto b atTop (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ t, CauchySeq (B t))
    (h : ∀ t, ∀ᶠ n in atTop, ∃ (D : Finset ℕ) (R : ℕ → ℂ),
      A n - B t n = ∑ s ∈ D, R s ∧
      ∀ s ∈ D, ‖R s‖ ≤ C * b s ^ 18 * (if s ≤ t then b t / b s else 1)) :
    ∃ z, Tendsto A atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hv : Tendsto (fun t => C * b t * ∑' s, b s ^ 17) atTop (𝓝 0) := by
    simpa using (hz.const_mul C).mul_const (∑' s, b s ^ 17)
  have he : 0 < ε / 3 := by linarith
  obtain ⟨t, ht⟩ := (hv.eventually (gt_mem_nhds he)).exists
  have hd : ∀ᶠ n in atTop, dist (A n) (B t n) < ε / 3 := by
    refine (h t).mono ?_
    rintro n ⟨D,R,e,hR⟩
    rw [dist_eq_norm, e]
    exact (scalar_sum b hb hm hs C hC t D R hR).trans_lt ht
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hd
  obtain ⟨n₁, hn₁⟩ := Metric.cauchySeq_iff.mp (hB t) (ε / 3) he
  refine ⟨max n₀ n₁, fun n hn m hm' => ?_⟩
  have x := hn₀ n (le_of_max_le_left hn)
  have y := hn₀ m (le_of_max_le_left hm')
  have z := hn₁ n (le_of_max_le_right hn) m (le_of_max_le_right hm')
  linarith [dist_triangle (A n) (B t n) (A m), dist_triangle_right (B t n) (A m) (B t m)]

/-- Simultaneous recovery of all ordered subword limits from the corresponding
retained connected data. Each subword can have its own constants. -/
theorem all_moments {k : ℕ} (odd : Fin k → Prop) (M : ℕ → Finset (Fin k) → ℂ)
    (b : ℕ → ℝ) (hb : ∀ s, 0 < b s) (hm : Antitone b)
    (hs : Summable fun s => b s ^ 17) (hz : Tendsto b atTop (𝓝 0))
    (h : ∀ I : Finset (Fin k), I.Nonempty →
      ∃ (C : ℝ) (B : ℕ → ℕ → ℂ), 0 ≤ C ∧ (∀ t, CauchySeq (B t)) ∧
        ∀ t, ∀ᶠ n in atTop, ∃ (D : Finset ℕ) (R : ℕ → ℂ),
          connected odd (M n) I - B t n = ∑ s ∈ D, R s ∧
          ∀ s ∈ D, ‖R s‖ ≤ C * b s ^ 18 * (if s ≤ t then b t / b s else 1)) :
    ∃ L : Finset (Fin k) → ℂ, ∀ I : Finset (Fin k), I.Nonempty →
      Tendsto (fun n => M n I) atTop (𝓝 (L I)) := by
  have hc : ∀ I : Finset (Fin k), ∃ z : ℂ,
      Tendsto (fun n => connected odd (M n) I) atTop (𝓝 z) := by
    intro I
    by_cases hi : I.Nonempty
    · obtain ⟨C, B, hC, hB, he⟩ := h I hi
      exact retained_limit _ B b hb hm hs hz C hC hB he
    · refine ⟨0, ?_⟩
      have he : ∀ n, connected odd (M n) I = 0 := by
        intro n
        rw [connected, if_neg hi]
      simp_rw [he]
      exact tendsto_const_nhds
  choose z hz' using hc
  refine ⟨fun I => ∑ π : Finpartition I, sign odd π * ∏ J ∈ π.parts, z J, fun I hi => ?_⟩
  simp_rw [expand odd _ hi]
  exact tendsto_finsetSum _ fun π _ => tendsto_const_nhds.mul
    (tendsto_finsetProd _ fun J _ => hz' J)

end Paper.OrderedCumulants

/-!
# Arbitrary finite ordered product readings

The reading can be evaluated on the same lattice or torus for all subwords.
We require no linearity or commutativity of the underlying insertions.
-/
set_option autoImplicit false
namespace Paper.OrderedCumulants
open Finset

variable {k : ℕ} {Label X : Type*}
    (read : ∀ {d : ℕ}, (Fin d → Label) → ((Fin d → X) → ℂ) → ℂ)
    (l : Fin k → Label) (u : Fin k → X → ℂ)

/-- Restrict a product reading to the increasing enumeration of a subword. -/
def subword (J : Finset (Fin k)) : ℂ :=
  read (fun i => l (J.orderEmbOfFin rfl i)) (fun x => ∏ i, u (J.orderEmbOfFin rfl i) (x i))

@[simp] theorem subword_univ :
    subword read l u univ = read l (fun x => ∏ i, u i (x i)) := by
  have h : ∀ (d : ℕ) (hd : (univ : Finset (Fin k)).card = d),
      read (fun i => l (univ.orderEmbOfFin hd i))
          (fun x => ∏ i, u (univ.orderEmbOfFin hd i) (x i)) =
        read l (fun x => ∏ i, u i (x i)) := by
    intro d hd
    have e : d = k := hd.symm.trans (by simp)
    cases e.symm
    have he : (id : Fin k → Fin k) = univ.orderEmbOfFin hd :=
      orderEmbOfFin_unique hd (fun _ => mem_univ _) strictMono_id
    rw [← he]
    rfl
  exact h _ rfl

/-- Exact signed identity before any limit. -/
theorem subword_expand (odd : Fin k → Prop) (hk : 0 < k) :
    read l (fun x => ∏ i, u i (x i)) =
      ∑ π : Finpartition (univ : Finset (Fin k)), sign odd π *
        ∏ J ∈ π.parts, connected odd (subword read l u) J := by
  rw [← subword_univ read l u]
  exact expand _ _ ⟨⟨0,hk⟩, mem_univ _⟩

/-- The empty word contributes at most one. All other words use only
the bounds on their nonempty connected subwords. -/
theorem subword_bound (odd : Fin k → Prop) (w : Finset (Fin k) → ℝ) (C : ℝ)
    (hw : ∀ J : Finset (Fin k), J.Nonempty → 0 ≤ w J)
    (hc : ∀ J : Finset (Fin k), J.Nonempty →
      ‖connected odd (subword read l u) J‖ ≤ C * w J)
    (h₀ : k = 0 → ‖read l (fun x => ∏ i, u i (x i))‖ ≤ 1) :
    ∃ f : Finpartition (univ : Finset (Fin k)) → ℂ,
      read l (fun x => ∏ i, u i (x i)) = ∑ π, f π ∧
      ∀ π, ‖f π‖ ≤ (max 1 C) ^ k * ∏ J ∈ π.parts, w J := by
  by_cases hk : 0 < k
  · rw [← subword_univ read l u]
    simpa only [card_univ, Fintype.card_fin] using
      expansion_bound odd (subword read l u)
        (I := univ) ⟨⟨0,hk⟩, mem_univ _⟩ w C (fun J _ => hw J) (fun J _ => hc J)
  · have he : k = 0 := Nat.eq_zero_of_not_pos hk
    subst k
    refine ⟨fun _ => read l (fun x => ∏ i, u i (x i)), ?_, fun π => ?_⟩
    · have h₁ : Fintype.card (Finpartition (univ : Finset (Fin 0))) = 1 := by
        rw [show (univ : Finset (Fin 0)) = ⊥ by simp]
        exact Fintype.card_unique
      rw [sum_const, card_univ, h₁, one_smul]
    · have hπ : π.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr (by simp)
      simpa only [hπ, prod_empty, pow_zero, one_mul] using h₀ rfl

end Paper.OrderedCumulants
