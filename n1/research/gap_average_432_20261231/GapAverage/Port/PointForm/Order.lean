import GapAverage.Port.PointForm.Field
import GapAverage.Port.PointForm.Positive
import GapAverage.Port.PointForm.Rapid

/-! # One field lowers the energy only a little

`Ord m V`: the vectors `φ_V(f) v` are bounded by one seminorm for all `v`. If `u` is a direction of positive energy, then `φ_V(G) v` decays faster than every power
of the frequency `⟨l, u⟩ > 0` of the atom `G` (`Ord.decay`). For `ψ = φ_V(G) v` the vector `(gen u + 2πi ⟨l, u⟩) ψ` is `φ_V(G)(gen u v) - φ_V(G') v`, with the
derivative of the window in `G'`, and `-i gen u ≥ 0` gives `⟨l, u⟩ ‖ψ‖ ≤ ‖(gen u + 2πi ⟨l, u⟩) ψ‖`. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology InnerProductSpace ComplexConjugate Real

open Filter Complex GoT GoT.Theory LatticeGap SchwartzKernel

namespace PointForm

variable {T : Theory} {m : ℕ}

/-- One seminorm for all vectors. -/
def Ord (T : Theory) (m : ℕ) (V : T.L) : Prop :=
  ∀ v : T.U.smooth, ∃ C, 0 ≤ C ∧ ∀ f : Test, ‖(T.field V f v : T.H)‖ ≤ C * sn m f

theorem exists_ord (h : Fields T) (V : T.L) : ∃ m, Ord T m V := by
  obtain ⟨N, hN⟩ := h.field_bound V
  obtain ⟨C, s, hC⟩ := hN 0
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) s
  refine ⟨m, fun v => ⟨|C| * ‖(T.U.energy N v : T.H)‖, by positivity, fun f => ?_⟩⟩
  have b := hC f v
  rw [Point.energy_zero, zero_add] at b
  have n : 0 ≤ s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := apply_nonneg _ _
  calc _ ≤ _ := b
    _ ≤ |C| * sn m f * ‖(T.U.energy N v : T.H)‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) n).trans (mul_le_mul_of_nonneg_left (hm f) (abs_nonneg C))
    _ = _ := by ring

theorem Ord.mono {n : ℕ} {V : T.L} (h : Ord T m V) (le : m ≤ n) : Ord T n V := fun v => by
  obtain ⟨C, C0, hC⟩ := h v
  exact ⟨C, C0, fun f => (hC f).trans (mul_le_mul_of_nonneg_left (sn_mono le f) C0)⟩

theorem Ord.on_atom {V : T.L} (h : Ord T m V) (v : T.U.smooth) (g : Test) :
    ∃ C, 0 ≤ C ∧ ∀ a, ‖(T.field V (atom g a) v : T.H)‖ ≤ C * wt a ^ m := by
  obtain ⟨C, C0, hC⟩ := h v
  obtain ⟨D, D0, hD⟩ := atom_bound g m
  exact ⟨C * D, mul_nonneg C0 D0, fun a => (hC _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hD a) C0)⟩

/-- The generator behind a field. -/
theorem gen_field_apply (h : Fields T) (V : T.L) (v : T.U.smooth) (e : E4) (f : Test) :
    T.U.gen e (T.field V f v) = T.field V f (T.U.gen e v) - T.field V (dir e f) v := by
  have g := LinearMap.congr_fun (LatticeDag.Sectors.gen_field h e V f) v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply] at g
  have g' : T.field V (dir e f) v = -(T.U.gen e (T.field V f v) - T.field V f (T.U.gen e v)) := by rw [g, neg_neg]; rfl
  rw [g']; abel

/-- The energy inequality. -/
theorem up_bound {u : E4} (hu : Up T.U u) (ψ : T.U.smooth) {r : ℝ} (r0 : 0 ≤ r) :
    r * ‖(ψ : T.H)‖ ≤ ‖(T.U.gen u ψ + (2 * π * I * (r : ℝ) : ℂ) • ψ : T.H)‖ := by
  set ρ : T.H := T.U.gen u ψ + (2 * π * I * (r : ℝ) : ℂ) • ψ with hρ
  have e : (-I * ⟪(ψ : T.H), ρ⟫_ℂ).re = (-I * ⟪(ψ : T.H), (T.U.gen u ψ : T.H)⟫_ℂ).re + 2 * π * r * ‖(ψ : T.H)‖ ^ 2 := by
    rw [hρ, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_add, add_re]
    congr 1
    have : -I * (2 * π * I * (r : ℝ) * ((‖(ψ : T.H)‖ : ℂ)) ^ 2) = ((2 * π * r * ‖(ψ : T.H)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination (-(2 * π * r * (‖(ψ : T.H)‖ : ℂ) ^ 2)) * I_mul_I
    exact (congrArg re this).trans (ofReal_re _)
  have b : (-I * ⟪(ψ : T.H), ρ⟫_ℂ).re ≤ ‖(ψ : T.H)‖ * ‖ρ‖ := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_neg, norm_I, one_mul]; exact norm_inner_le_norm _ _
  have p := hu ψ
  by_cases n0 : ‖(ψ : T.H)‖ = 0
  · rw [n0, mul_zero]; exact norm_nonneg _
  have n1 : 0 < ‖(ψ : T.H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm n0)
  refine le_of_mul_le_mul_left ?_ n1
  have : r * ‖(ψ : T.H)‖ ^ 2 ≤ 2 * π * r * ‖(ψ : T.H)‖ ^ 2 := by
    have := Real.pi_gt_three
    have : 0 ≤ r * ‖(ψ : T.H)‖ ^ 2 := by positivity
    nlinarith
  nlinarith

/-- The recursion for one atom. -/
theorem up_atom (h : Fields T) (V : T.L) {u : E4} (hu : Up T.U u) (v : T.U.smooth) (g : Test) (a : E4 × E4) :
    max ⟪a.2, u⟫_ℝ 0 * ‖(T.field V (atom g a) v : T.H)‖ ≤
      ‖(T.field V (atom g a) (T.U.gen u v) : T.H)‖ + ‖(T.field V (atom (dir u g) a) v : T.H)‖ := by
  rcases le_total ⟪a.2, u⟫_ℝ 0 with l | l
  · rw [max_eq_right l, zero_mul]; positivity
  rw [max_eq_left l]
  refine (up_bound hu _ l).trans ?_
  have e : (T.U.gen u (T.field V (atom g a) v) + (2 * π * I * (⟪a.2, u⟫_ℝ : ℝ) : ℂ) • (T.field V (atom g a) v) : T.U.smooth) =
      T.field V (atom g a) (T.U.gen u v) - T.field V (atom (dir u g) a) v := by
    rw [gen_field_apply h, dir_atom, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]; abel
  have e' := congrArg (Subtype.val : T.U.smooth → T.H) e
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub] at e'
  rw [e']
  exact norm_sub_le _ _

/-- Rapid decay in the wrong direction of the energy. -/
theorem Ord.decay (h : Fields T) {V : T.L} (hV : Ord T m V) {u : E4} (hu : Up T.U u) (n : ℕ) : ∀ (v : T.U.smooth) (g : Test),
    ∃ C, 0 ≤ C ∧ ∀ a : E4 × E4, max ⟪a.2, u⟫_ℝ 0 ^ n * ‖(T.field V (atom g a) v : T.H)‖ ≤ C * wt a ^ m := by
  induction n with
  | zero => intro v g; simpa using hV.on_atom v g
  | succ n ih =>
    intro v g
    obtain ⟨C, C0, hC⟩ := ih (T.U.gen u v) g
    obtain ⟨D, D0, hD⟩ := ih v (dir u g)
    refine ⟨C + D, add_nonneg C0 D0, fun a => ?_⟩
    set θ := max ⟪a.2, u⟫_ℝ 0 with hθ
    have θ0 : 0 ≤ θ := le_max_right _ _
    calc θ ^ (n + 1) * ‖(T.field V (atom g a) v : T.H)‖ = θ ^ n * (θ * ‖(T.field V (atom g a) v : T.H)‖) := by ring
      _ ≤ θ ^ n * (‖(T.field V (atom g a) (T.U.gen u v) : T.H)‖ + ‖(T.field V (atom (dir u g) a) v : T.H)‖) :=
        mul_le_mul_of_nonneg_left (up_atom h V hu v g a) (by positivity)
      _ ≤ C * wt a ^ m + D * wt a ^ m := by rw [mul_add]; exact add_le_add (hC a) (hD a)
      _ = _ := (add_mul _ _ _).symm

end PointForm
