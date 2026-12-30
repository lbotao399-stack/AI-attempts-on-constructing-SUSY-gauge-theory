import GoT.Compat
import GoT.Lib.Shrink
import GoT.Lib.Move
import GoT.Stmt.Separation

/-!
# Comparing short-distance expansions

`bound_of_forms`: if all matrix elements of `c i + Z i` at the origin are `O(ρ i)`, then so is
`ℓ (Z i)` for each `ℓ` that kills static labels. `product_rule`: derivations act on the
coefficients by the product rule. From the proof of `ExpansionCompatible`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT.Expand

open Theory

variable {T : Theory}

/-- Matrix elements at a point control labels, uniformly in a family. The constant `B` may depend on the
vectors; `c i` may not. -/
theorem bound_of_forms (Sep : Stmt.Separation) (h : Core T) (N : ℕ) (ℓ : T.L →ₗ[ℂ] ℂ)
    (hℓ : ∀ V, T.Static V → ℓ V = 0) {ι : Type*} (Z : ι → T.L) (hZ : ∀ i, Z i ∈ T.dim N)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (c : ι → ℂ)
    (H : ∀ v w : T.U.smooth, ∃ B : ℝ, ∀ i, ∀ e : ℕ → Test, ShrinksTo 0 e → ∀ s > 0, ∀ᶠ j in atTop,
      ‖⟪(w : T.H), (c i • v + T.field (Z i) (e j) v : T.U.smooth)⟫_ℂ‖ ≤ B * ρ i + s) :
    ∃ C : ℝ, ∀ i, ‖ℓ (Z i)‖ ≤ C * ρ i := by
  obtain ⟨F, K, hF⟩ := Sep T h N ℓ hℓ
  choose B hB using H
  refine ⟨K * ∑ p ∈ F, |B p.2 p.1|, fun i => ?_⟩
  obtain ⟨e, he⟩ := exists_shrinks 0
  have k (s : ℝ) (hs : 0 < s) : ‖ℓ (Z i)‖ ≤ K * ((∑ p ∈ F, |B p.2 p.1|) * ρ i + s) := by
    refine hF (Z i) (hZ i) (c i) _ e he fun p hp => (hB p.2 p.1 i e he s hs).mono fun j hj => hj.trans ?_
    have : B p.2 p.1 ≤ ∑ p ∈ F, |B p.2 p.1| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun p : T.U.smooth × T.U.smooth => |B p.2 p.1|)
        (fun _ _ => abs_nonneg _) hp)
    gcongr
    exact hρ i
  have t : Tendsto (fun s : ℝ => K * ((∑ p ∈ F, |B p.2 p.1|) * ρ i + s)) (𝓝[>] 0)
      (𝓝 (K * ((∑ p ∈ F, |B p.2 p.1|) * ρ i + 0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [add_zero, ← mul_assoc] at t
  exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun s hs => k s hs)

/-- A quantity that depends on two points and on three densities at `x`, `y`, `0` is `O(dist^δ)` in
the limit, on shapes at time zero. -/
def Small (κ δ r : ℝ) (G : E4 → E4 → Test → Test → Test → ℂ) : Prop :=
  ∃ B : ℝ, ∀ x y, (x, y) ∈ Shape κ r → x 0 = 0 → y 0 = 0 → ∀ f g e : ℕ → Test,
    ShrinksTo x f → ShrinksTo y g → ShrinksTo 0 e → ∀ s > 0, ∀ᶠ j in atTop,
      ‖G x y (f j) (g j) (e j)‖ ≤ B * dist x y ^ δ + s

theorem Small.sub {κ δ r} {G G' : E4 → E4 → Test → Test → Test → ℂ} (a : Small κ δ r G)
    (b : Small κ δ r G') : Small κ δ r fun x y f g e => G x y f g e - G' x y f g e := by
  obtain ⟨A, a⟩ := a
  obtain ⟨B, b⟩ := b
  refine ⟨A + B, fun x y p x0 y0 f g e hf hg he s hs => ?_⟩
  filter_upwards [a x y p x0 y0 f g e hf hg he (s / 2) (by positivity),
    b x y p x0 y0 f g e hf hg he (s / 2) (by positivity)] with j ha hb
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- The error of an expansion, as a form. -/
def err {n m : ℕ} (S : T.ShortDistance n m) (V W : T.L) (v w : T.U.smooth) (x y : E4)
    (f g e : Test) : ℂ :=
  ⟪(w : T.H), (T.field V f (T.field W g v) - S.c x y V W • v
    - T.field (S.D x y V W) e v : T.U.smooth)⟫_ℂ

theorem err_small {n m : ℕ} (S : T.ShortDistance n m) {V W : T.L} (hV : V ∈ T.dim n)
    (hW : W ∈ T.dim m) (v w : T.U.smooth) {κ δ r : ℝ} (hδ : δ ≤ S.δ) (hr : r ≤ S.r₀ κ) (r1 : r ≤ 1) :
    Small κ δ r (err S V W v w) := by
  obtain ⟨C, hC⟩ := S.remainder κ V hV W hW
  refine ⟨|C| * ‖(T.U.energy S.weight w : T.H)‖ * ‖(T.U.energy S.weight v : T.H)‖,
    fun x y p x0 y0 f g e hf hg he s hs => ?_⟩
  refine (hC x y ⟨p.1, p.2.1.trans hr, p.2.2⟩ x0 y0 f g e hf hg he v w s hs).mono fun j hj => hj.trans ?_
  have d0 : 0 < dist x y := dist_pos.mpr p.1
  have q : dist x y ^ S.δ ≤ dist x y ^ δ :=
    Real.rpow_le_rpow_of_exponent_ge d0 (p.2.1.trans r1) hδ
  have q0 : 0 ≤ dist x y ^ S.δ := Real.rpow_nonneg d0.le _
  have : C * dist x y ^ S.δ ≤ |C| * dist x y ^ δ :=
    mul_le_mul (le_abs_self C) q q0 (abs_nonneg C)
  calc _ ≤ |C| * dist x y ^ δ * ‖(T.U.energy S.weight w : T.H)‖ *
        ‖(T.U.energy S.weight v : T.H)‖ + s := by gcongr
    _ = _ := by ring

/-- A family of labels of bounded dimension with small matrix elements at the origin is negligible. -/
theorem negligible_of_small (Sep : Stmt.Separation) (h : Core T) (N : ℕ) (Z : E4 → E4 → T.L)
    (hZ : ∀ x y, Z x y ∈ T.dim N) (c : E4 → E4 → ℂ)
    (H : ∀ κ, ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ v w : T.U.smooth, Small κ δ r fun x y _ _ e =>
      ⟪(w : T.H), (c x y • v + T.field (Z x y) e v : T.U.smooth)⟫_ℂ) : T.Negligible Z := by
  intro κ ℓ hℓ
  obtain ⟨δ, r, δ0, r0, H⟩ := H κ
  obtain ⟨C, hC⟩ := bound_of_forms Sep h N ℓ hℓ
    (ι := {p : E4 × E4 // p ∈ Shape κ r ∧ p.1 0 = 0 ∧ p.2 0 = 0})
    (fun p => Z p.1.1 p.1.2) (fun _ => hZ _ _) (fun p => dist p.1.1 p.1.2 ^ δ)
    (fun _ => Real.rpow_nonneg dist_nonneg _) (fun p => c p.1.1 p.1.2) fun v w => by
      obtain ⟨B, hB⟩ := H v w
      refine ⟨B, fun p e he s hs => ?_⟩
      obtain ⟨f, hf⟩ := exists_shrinks p.1.1
      obtain ⟨g, hg⟩ := exists_shrinks p.1.2
      exact hB _ _ p.2.1 p.2.2.1 p.2.2.2 f g e hf hg he s hs
  exact ⟨C, δ, r, δ0, r0, fun x y p x0 y0 => hC ⟨(x, y), p, x0, y0⟩⟩

theorem unique (Sep : Stmt.Separation) (h : Core T) {n m : ℕ} (S S' : T.ShortDistance n m) {V W : T.L}
    (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :
    T.Negligible fun x y => S.D x y V W - S'.D x y V W := by
  refine negligible_of_small Sep h (max S.order S'.order) _
    (fun x y => sub_mem (h.dim_mono (le_max_left _ _) (S.D_mem x y V hV W hW))
      (h.dim_mono (le_max_right _ _) (S'.D_mem x y V hV W hW)))
    (fun x y => S.c x y V W - S'.c x y V W) fun κ => ?_
  refine ⟨min S.δ S'.δ, min (min (S.r₀ κ) (S'.r₀ κ)) 1, lt_min S.δ_pos S'.δ_pos,
    lt_min (lt_min (S.r₀_pos κ) (S'.r₀_pos κ)) one_pos, fun v w => ?_⟩
  have a := err_small S hV hW v w (κ := κ) (min_le_left S.δ S'.δ)
    ((min_le_left _ 1).trans (min_le_left (S.r₀ κ) (S'.r₀ κ))) (min_le_right _ _)
  have b := err_small S' hV hW v w (κ := κ) (min_le_right S.δ S'.δ)
    ((min_le_left _ 1).trans (min_le_right (S.r₀ κ) (S'.r₀ κ))) (min_le_right _ _)
  convert b.sub a using 6 with x y f g e
  rw [err, err, ← inner_sub_right, ← Submodule.coe_sub]
  congr 2
  simp only [map_sub, LinearMap.sub_apply, sub_smul]
  abel

/-- The product rule for an operator `A` with a formal adjoint that acts on fields as a derivation
`d`, graded by `p`. -/
theorem product_rule (Sep : Stmt.Separation) (h : Core T) {n m n₁ m₂ : ℕ} (S : T.ShortDistance n m)
    (S₁ : T.ShortDistance n₁ m) (S₂ : T.ShortDistance n m₂) {V W : T.L}
    (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (A A' : Module.End ℂ T.U.smooth) (d p : Module.End ℂ T.L)
    (adj : ∀ v w : T.U.smooth, ⟪(w : T.H), (A v : T.H)⟫_ℂ = ⟪(A' w : T.H), (v : T.H)⟫_ℂ)
    (comm : ∀ V (f : Test), A * T.field V f - T.field (p V) f * A = T.field (d V) f)
    (pV : p V ∈ T.dim n) (pW : p W ∈ T.dim m) (dV : d V ∈ T.dim n₁) (dW : d W ∈ T.dim m₂)
    (k : ℕ) (dd : ∀ X ∈ T.dim S.order, d X ∈ T.dim (S.order + k))
    (cov : ∀ x y, S.c x y (p V) (p W) = S.c x y V W ∧ S.D x y (p V) (p W) = p (S.D x y V W)) :
    T.Negligible fun x y => d (S.D x y V W) - S₁.D x y (d V) W - S₂.D x y (p V) (d W) := by
  have mv (X) (f : Test) (u : T.U.smooth) :
      A (T.field X f u) = T.field (p X) f (A u) + T.field (d X) f u := by
    have := congrArg (fun B : Module.End ℂ T.U.smooth => B u) (comm X f)
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
    rw [← this]; abel
  refine negligible_of_small Sep h (max (S.order + k) (max S₁.order S₂.order)) _
    (fun x y => sub_mem (sub_mem (h.dim_mono (le_max_left _ _) (dd _ (S.D_mem x y V hV W hW)))
      (h.dim_mono ((le_max_left _ _).trans (le_max_right _ _)) (S₁.D_mem x y _ dV W hW)))
      (h.dim_mono ((le_max_right _ _).trans (le_max_right _ _)) (S₂.D_mem x y _ pV _ dW)))
    (fun x y => -(S₁.c x y (d V) W + S₂.c x y (p V) (d W))) fun κ => ?_
  refine ⟨min S.δ (min S₁.δ S₂.δ), min (min (S.r₀ κ) (min (S₁.r₀ κ) (S₂.r₀ κ))) 1,
    lt_min S.δ_pos (lt_min S₁.δ_pos S₂.δ_pos),
    lt_min (lt_min (S.r₀_pos κ) (lt_min (S₁.r₀_pos κ) (S₂.r₀_pos κ))) one_pos, fun v w => ?_⟩
  have r0 := (min_le_left (min (S.r₀ κ) (min (S₁.r₀ κ) (S₂.r₀ κ))) 1).trans (min_le_left _ _)
  have r' := (min_le_left (min (S.r₀ κ) (min (S₁.r₀ κ) (S₂.r₀ κ))) 1).trans (min_le_right _ _)
  have δ' := min_le_right S.δ (min S₁.δ S₂.δ)
  have a := err_small S hV hW v (A' w) (κ := κ) (min_le_left S.δ (min S₁.δ S₂.δ)) r0 (min_le_right _ _)
  have b := err_small S pV pW (A v) w (κ := κ) (min_le_left S.δ (min S₁.δ S₂.δ)) r0 (min_le_right _ _)
  have c₁ := err_small S₁ dV hW v w (κ := κ) (δ'.trans (min_le_left _ _)) (r'.trans (min_le_left _ _))
    (min_le_right _ _)
  have c₂ := err_small S₂ pV dW v w (κ := κ) (δ'.trans (min_le_right _ _)) (r'.trans (min_le_right _ _))
    (min_le_right _ _)
  convert c₁.sub ((a.sub b).sub c₂) using 6 with x y f g e
  simp only [err]
  rw [← adj, ← inner_sub_right, ← inner_sub_right, ← inner_sub_right, ← Submodule.coe_sub,
    ← Submodule.coe_sub, ← Submodule.coe_sub, (cov x y).1, (cov x y).2]
  congr 2
  simp only [map_sub, map_smul, mv, map_add, LinearMap.sub_apply, neg_smul, add_smul]
  abel

theorem par_cov {n m : ℕ} (S : T.ShortDistance n m) {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m)
    (x y : E4) : S.c x y (T.par V) (T.par W) = S.c x y V W ∧
      S.D x y (T.par V) (T.par W) = T.par (S.D x y V W) := by
  have u : ((-1 : SL2)).1 ∈ unitary M2 := by
    rw [Matrix.SpecialLinearGroup.coe_neg]
    exact unitary.mem_iff.mpr (by simp)
  have q (z : E4) : euc z = (-1 : SL2).1 * euc z * ((-1 : SL2).1)ᵀ := by
    rw [Matrix.SpecialLinearGroup.coe_neg]
    simp
  exact S.covariant (-1) (-1) u u x y x y (q x) (q y) V hV W hW

end GoT.Expand
