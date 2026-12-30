import LapGrid

/-!
# An entire interpolant on each uniform mesh of the interior interval
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {r : ℝ} {f : ℝ → H}

theorem mesh (p : 0 < r) (h : Hankel r f) (n : ℕ) (m : 0 < n) :
    ∃ F : ℂ → H, Differentiable ℂ F ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ ‖f (-(r/2))‖ + ‖f (r/2)‖) ∧
      ∀ (x : ℝ) (k : ℕ), 0 < k → k ≤ 2*n → (x+1)*n = (k : ℝ) → F x = f (x*(r/2)) := by
  let t : ℝ → ℝ := fun i => (i / n - 1) * (r/2)
  have a : (1 : ℝ) ≤ n := by exact_mod_cast m
  have b (i : ℝ) (e : 0 ≤ i) (u : i ≤ 2*n+1) : t i ∈ Icc (-r) r := by
    have j : i/n ≤ 3 := (div_le_iff₀ (by positivity : (0 : ℝ) < n)).2 (by linarith)
    unfold t
    exact ⟨by nlinarith [div_nonneg e (Nat.cast_nonneg n)],by nlinarith⟩
  let v : ℕ → H := fun k => f (t k)
  let w : ℕ → H := fun k => f (t (k+(1/2:ℝ)))
  have s (i : ℕ) (hi : i ≤ 2*n) (j : ℕ) (hj : j ≤ 2*n) :
      ⟪v (i+1),v j⟫_ℂ = ⟪v i,v (j+1)⟫_ℂ ∧ ⟪v (i+1),v j⟫_ℂ = ⟪w i,w j⟫_ℂ := by
    have l : (i:ℝ) ≤ 2*n := by exact_mod_cast hi
    have k : (j:ℝ) ≤ 2*n := by exact_mod_cast hj
    unfold v w
    constructor <;> apply h
    all_goals
      first
      | apply b <;> push_cast <;> first | positivity | linarith
      | unfold t; push_cast; ring
  obtain ⟨G,d,e,u⟩ := grid (n := 2*n) v w
    (fun i l j k => (s i l j k).1) (fun i l j k => (s i l j k).2)
  refine ⟨fun z => G ((z+1)*n),d.comp ((differentiable_id.add_const _).mul_const _),?_,?_⟩
  · intro z hz
    have a₀ : t 0 = -(r/2) := by simp [t]
    have a₁ : t (2*n) = r/2 := by unfold t;field_simp;ring
    have b₀ : v 0 = f (-(r/2)) := by simp only [v,Nat.cast_zero,a₀]
    have b₁ : v (2*n) = f (r/2) := by simp only [v,Nat.cast_mul,Nat.cast_ofNat,a₁]
    rw [← b₀,← b₁]
    have q := abs_le.mp ((abs_re_le_norm z).trans hz)
    apply u <;> simp <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · intro x k q r' y
    have l : ((x : ℂ)+1)*n = (k:ℂ) := by exact_mod_cast congrArg Complex.ofReal y
    have j : t k = x * (r/2) := by unfold t;rw [← y,mul_div_cancel_right₀ _ (by positivity)];ring
    change G (((x:ℂ)+1)*n) = _
    rw [l,e k q r']
    exact congrArg f j

#print axioms LocalHankel.mesh
end LocalHankel
