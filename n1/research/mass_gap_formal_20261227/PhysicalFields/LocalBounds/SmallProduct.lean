import LocalBounds.ActualProduct

/-!
# Passing an asymptotically small error through an unbounded factor

Use C2 on the normalized difference and the other factor jointly. The
estimate after the product is first on cuts, then on the full common
domain by the summable two-variable weight.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

variable {N : ℝ} {d : ℕ} {ι : Type*} {l : Filter ι} {P Q : ι → Ops D} {c : ι → ℂ}

theorem Compose.enlarge_growth (h : cutGrowth s A M n) (hc : M ≤ N) (hd : n ≤ d) :
    cutGrowth s A N d :=
  ⟨h.1.trans hc, fun e he => (h.2 e he).trans
    (mul_le_mul hc (pow_le_pow_right₀ (by linarith) hd) (by positivity) (h.1.trans hc))⟩

theorem Compose.actual_bound_form (m : Motion s) (h : cutGrowth s A M n) (u v : D) :
    ‖⟪u,A.act v⟫_ℂ‖ ≤ ∑' p : ℕ × ℕ, M * 2^n * (s.weight u n p.1 * s.weight v n p.2) := by
  have a := (actualPoint h).regular_bound m u v 0
  have z (x : D) : m.move 0 x = x := by
    apply Subtype.ext
    change m.U 0 x = (x:H)
    rw [m.zero];rfl
  rw [z,z,actual_regular m] at a
  exact a

theorem Compose.vanish_form (m : Motion s) (h : ∀ᶠ k in l, cutGrowth s (P k) M n)
    (hc : Tendsto c l (𝓝 0)) (u v : D) :
    Tendsto (fun k => c k * ⟪u,(P k).act v⟫_ℂ) l (𝓝 0) := by
  let K := ∑' p : ℕ × ℕ, M * 2^n * (s.weight u n p.1 * s.weight v n p.2)
  have a : Tendsto (fun k => ‖c k‖*K) l (𝓝 0) := by simpa using hc.norm.mul_const K
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a
  filter_upwards [h] with k hk
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (actual_bound_form m hk u v) (norm_nonneg _)

def Compose.windowPair (m : Motion s) (a b : Bool) (A B : Ops D) :=
  ∀ t : ℝ, |t| < 1/4 → ∀ u : ℝ, |u| < 1/4 →
    translateOp m (t • basis 0) A * translateOp m (u • basis 0) B =
      gradePhase a b • (translateOp m (u • basis 0) B * translateOp m (t • basis 0) A)

include g pos in
theorem Compose.eventual_product (h : ∀ᶠ k in l, cutGrowth s (P k) M n)
    (j : ∀ᶠ k in l, cutGrowth s (Q k) N d)
    (w : ∀ᶠ k in l, windowPair m a b (P k) (Q k)) :
    ∃ (p : ℕ) (C : ℝ), ∀ᶠ k in l, cutGrowth s (P k * Q k) C p := by
  let K := {k // cutGrowth s (P k) M n ∧ cutGrowth s (Q k) N d ∧ windowPair m a b (P k) (Q k)}
  let X (k : K) (i : Bool) := if i then Q k.val else P k.val
  let par (_ : K) (i : Bool) := if i then b else a
  have bnd : ∀ k i, cutGrowth s (X k i) (max 0 (max M N)) (max n d) := by
    intro k i
    cases i
    · exact enlarge_growth k.property.1 ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
    · exact enlarge_growth k.property.2.1 ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)
  have win (k : K) : windowLocal m (X k) (par k) := by
    intro i j hn t ht u hu
    cases i <;> cases j
    · exact False.elim (hn rfl)
    · exact k.property.2.2 t ht u hu
    · exact phase_reverse (k.property.2.2 u hu t ht)
    · exact False.elim (hn rfl)
  obtain ⟨p,C,hC⟩ := actual_bounds (g:=g) pos (le_max_left _ _) bnd win
  refine ⟨p,C,?_⟩
  filter_upwards [h,j,w] with k hk jk wk
  exact hC ⟨k,hk,jk,wk⟩

include g pos in
theorem Compose.vanish_product (h : ∀ᶠ k in l, cutGrowth s (P k) M n)
    (j : ∀ᶠ k in l, cutGrowth s (Q k) N d)
    (w : ∀ᶠ k in l, windowPair m a b (P k) (Q k))
    (hc : Tendsto c l (𝓝 0)) (u v : D) :
    Tendsto (fun k => c k * ⟪u,(P k * Q k).act v⟫_ℂ) l (𝓝 0) := by
  obtain ⟨_,_,hC⟩ := eventual_product (g:=g) pos h j w
  exact vanish_form m hC hc u v

#print axioms XuGap.Compose.enlarge_growth
#print axioms XuGap.Compose.actual_bound_form
#print axioms XuGap.Compose.vanish_form
#print axioms XuGap.Compose.eventual_product
#print axioms XuGap.Compose.vanish_product
end XuGap
