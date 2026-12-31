import GoT.Stmt.RotationCovariance
import WardLib.Pole
import WardLib.Probe

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

/-! From estimates at the time-zero direction `e₁` to estimates uniform in the direction. Used by N5. -/

namespace GoT.WardProof.Spread

open Theory

variable {T : Theory}

/-- `O(s^δ)` for some positive power. -/
def Pow (u : ℝ → ℂ) : Prop :=
  ∃ C δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ s, 0 < s → s ≤ r → ‖u s‖ ≤ C * s ^ δ

theorem Pow.unif {ι : Type*} [Fintype ι] {u : ι → ℝ → ℂ} (h : ∀ i, Pow (u i)) :
    ∃ C δ r : ℝ, 0 ≤ C ∧ 0 < δ ∧ 0 < r ∧ ∀ i s, 0 < s → s ≤ r → ‖u i s‖ ≤ C * s ^ δ := by
  classical
  suffices H : ∀ t : Finset ι, ∃ C δ r : ℝ, 0 ≤ C ∧ 0 < δ ∧ 0 < r ∧ ∀ i ∈ t, ∀ s, 0 < s → s ≤ r →
      ‖u i s‖ ≤ C * s ^ δ by
    obtain ⟨C, δ, r, a, b, c, d⟩ := H Finset.univ
    exact ⟨C, δ, r, a, b, c, fun i => d i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0, 1, 1, le_rfl, one_pos, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i t _ ih =>
    obtain ⟨C, δ, r, C0, d0, r0, H⟩ := ih
    obtain ⟨C', δ', r', d0', r0', H'⟩ := h i
    refine ⟨max C |C'|, min δ δ', min 1 (min r r'), C0.trans (le_max_left _ _), lt_min d0 d0',
      lt_min one_pos (lt_min r0 r0'), fun j hj s s0 hs => ?_⟩
    have s1 : s ≤ 1 := hs.trans (min_le_left _ _)
    have sr : s ≤ r := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
    have sr' : s ≤ r' := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
    have q := Real.rpow_nonneg s0.le (min δ δ')
    have q1 := Real.rpow_nonneg s0.le δ
    have q2 := Real.rpow_nonneg s0.le δ'
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine (H' s s0 sr').trans ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right C _)) q2).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge s0 s1 (min_le_right _ _))
        (C0.trans (le_max_left _ _))
    · refine (H j hj s s0 sr).trans ((mul_le_mul_of_nonneg_right (le_max_left C |C'|) q1).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge s0 s1 (min_le_left _ _))
        (C0.trans (le_max_left _ _))

/-- The coordinates of a rotated label are bounded over the unitary pairs. -/
theorem rot_bdd (h : Core T) (V : T.L) (ℓ : T.L →ₗ[ℂ] ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ g : SL2 × SL2,
    g.1.1 ∈ unitary M2 → g.2.1 ∈ unitary M2 → ‖ℓ (T.rot g V)‖ ≤ K := by
  obtain ⟨p, hp⟩ := h.rot_poly V ℓ
  refine ⟨∑ m ∈ p.support, ‖p.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun g h1 h2 => ?_⟩
  rw [show g = (g.1, g.2) from rfl, hp, MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  split_ifs
  · exact entry_norm_bound_of_unitary h1 _ _
  · exact entry_norm_bound_of_unitary h2 _ _

theorem inv_unitary {A : SL2} (h : A.1 ∈ unitary M2) : (A⁻¹).1 ∈ unitary M2 := by
  have e : (A⁻¹).1 = star A.1 := by
    have a : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    calc (A⁻¹).1 = (A⁻¹).1 * (A.1 * star A.1) := by rw [Unitary.mul_star_self_of_mem h, mul_one]
      _ = star A.1 := by rw [← mul_assoc, a, one_mul]
  rw [e]; exact Unitary.star_mem h

/-- The static labels. -/
def St (T : Theory) : Submodule ℂ T.L := ⨅ μ, LinearMap.ker (T.der μ)

theorem mem_St {V : T.L} : V ∈ St T ↔ T.Static V := by simp [St, Theory.Static]

/-- Coordinates modulo static labels. -/
theorem coords_static (h : Core T) (n : ℕ) : ∃ (d : ℕ) (X : Fin d → T.L) (f : Fin d → T.L →ₗ[ℂ] ℂ),
    (∀ i V, T.Static V → f i V = 0) ∧ ∀ V ∈ T.dim n, T.Static (V - ∑ i, f i V • X i) := by
  have := h.dim_finite n
  let q := (St T).mkQ
  let E := (T.dim n).map q
  let b := Module.finBasis ℂ E
  choose f hf using fun i => (b.coord i).exists_extend
  choose X _ hX using fun i => Submodule.mem_map.mp (b i).2
  refine ⟨_, X, fun i => f i ∘ₗ q, fun i V hV => ?_, fun V hV => ?_⟩
  · have : q V = 0 := by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact mem_St.mpr hV
    rw [LinearMap.comp_apply, this, map_zero]
  · rw [← mem_St, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    change q _ = 0
    let v : E := ⟨q V, Submodule.mem_map_of_mem hV⟩
    have k (i) : f i (q V) = b.repr v i := by
      have := LinearMap.congr_fun (hf i) v; simpa using this
    have s := congrArg (Submodule.subtype _) (b.sum_repr v)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at s
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, LinearMap.comp_apply, hX, k]
    exact s.symm

/-- Rotations keep static labels static. -/
theorem static_rot (RC : Stmt.RotationCovariance) (h : Core T) (g : SL2 × SL2) {V : T.L} (hV : T.Static V) :
    T.Static (T.rot g V) := by
  have dd0 (α α') : T.dd α α' V = 0 := by simp [Theory.dd, hV _]
  have gg (X : T.L) : T.rot g⁻¹ (T.rot g X) = X := by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  have z (β β') : T.dd β β' (T.rot g V) = 0 := by
    have k := (RC T h g.1⁻¹ g.2⁻¹ (T.rot g V)).1 β β'
    rw [show ((g.1⁻¹, g.2⁻¹) : SL2 × SL2) = g⁻¹ from rfl, gg] at k
    simp only [dd0, smul_zero, Finset.sum_const_zero] at k
    have := congrArg (T.rot g) k
    have gg' (X : T.L) : T.rot g (T.rot g⁻¹ X) = X := by
      rw [← Module.End.mul_apply, ← map_mul]; simp
    rwa [gg', map_zero] at this
  intro μ
  have z00 := z 0 0; have z01 := z 0 1; have z10 := z 1 0; have z11 := z 1 1
  simp [Theory.dd, tm, pauli, Fin.sum_univ_four] at z00 z01 z10 z11
  have t (X : T.L) (e : I • X = 0) : X = 0 := (smul_eq_zero.mp e).resolve_left I_ne_zero
  fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (norm := module) (1/2 : ℂ) • z00 + (1/2 : ℂ) • z11
  · exact t _ (by linear_combination (norm := module) (-1/2 : ℂ) • z01 + (-1/2 : ℂ) • z10)
  · linear_combination (norm := module) (1/2 : ℂ) • z10 - (1/2 : ℂ) • z01
  · exact t _ (by linear_combination (norm := module) (1/2 : ℂ) • z11 - (1/2 : ℂ) • z00)

/-- A pair (constant, label) is small at `e₁`: its vacuum value, and each coordinate blind to numbers. -/
def Sm1 (T : Theory) (vev : T.L →ₗ[ℂ] ℂ) (z : ℝ → ℂ) (Z : ℝ → T.L) : Prop :=
  Pow (fun s => z s + vev (Z s)) ∧ ∀ ℓ : T.L →ₗ[ℂ] ℂ, (∀ V, T.Static V → ℓ V = 0) → Pow fun s => ℓ (Z s)

theorem bilin {n m d d' : ℕ} {e : Fin d → T.L} {f : Fin d → T.L →ₗ[ℂ] ℂ} {e' : Fin d' → T.L}
    {f' : Fin d' → T.L →ₗ[ℂ] ℂ} (h : ∀ V ∈ T.dim n, V = ∑ i, f i V • e i)
    (h' : ∀ V ∈ T.dim m, V = ∑ i, f' i V • e' i) (B : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ) {V W : T.L} (hV : V ∈ T.dim n)
    (hW : W ∈ T.dim m) : B V W = ∑ i, ∑ j, f i V * f' j W * B (e i) (e' j) := by
  conv_lhs => rw [h V hV, h' W hW]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Finitely many bilinear estimates at `e₁` give one estimate for all rotated labels. -/
theorem spread (SF : Stmt.StaticField) (RC : Stmt.RotationCovariance) (h : Core T) {vev : T.L →ₗ[ℂ] ℂ}
    (hv : ∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x)
    (hr : ∀ g V, vev (T.rot g V) = vev V) {ι : Type*} [Fintype ι] {n m K : ℕ}
    (z : ι → ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ) (Z : ι → ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L)
    (hZ : ∀ i s, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, Z i s V W ∈ T.dim K)
    (H : ∀ i, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, Sm1 T vev (fun s => z i s V W) fun s => Z i s V W)
    {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (A : ℝ) (P : T.Probe) :
    ∃ C δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ s, 0 < s → s ≤ r → ∀ g : SL2 × SL2, g.1.1 ∈ unitary M2 →
      g.2.1 ∈ unitary M2 → ∀ a : ι → ℂ, (∀ i, ‖a i‖ ≤ A) →
      ‖P.on (∑ i, a i * z i s (T.rot g⁻¹ V) (T.rot g⁻¹ W))
        (T.rot g (∑ i, a i • Z i s (T.rot g⁻¹ V) (T.rot g⁻¹ W)))‖ ≤ C * s ^ δ := by
  obtain ⟨ℓ, l0, hl⟩ := Probe.probe_split SF h hv P
  obtain ⟨d, e, f, me, xe⟩ := Pole.coords h n
  obtain ⟨d', e', f', me', xe'⟩ := Pole.coords h m
  obtain ⟨k, X, t, t0, xt⟩ := coords_static h K
  -- the finite family of scalar functions
  let B : Option (Fin k) → ι → ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ := fun o i s =>
    o.elim (z i s + (Z i s).compr₂ vev) fun q => (Z i s).compr₂ (t q)
  have hB (q : Option (Fin k) × ι × Fin d × Fin d') : Pow fun s => B q.1 q.2.1 s (e q.2.2.1) (e' q.2.2.2) := by
    obtain ⟨o, i, a, b⟩ := q
    have k := H i _ (me a) _ (me' b)
    cases o with
    | none => simpa [B] using k.1
    | some q => simpa [B] using k.2 (t q) (t0 q)
  obtain ⟨C, δ, r, C0, d0, r0, hC⟩ := Pow.unif hB
  choose F F0 hF using fun i => rot_bdd h V (f i)
  choose F' F0' hF' using fun i => rot_bdd h W (f' i)
  choose G G0 hG using fun i => rot_bdd h (X i) ℓ
  let N : ℝ := ∑ _i : ι, ∑ i, ∑ j, |A| * (F i * F' j)
  have N0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (F0 i) (F0' j))
  refine ⟨(‖P.lam‖ + ∑ i, G i) * (N * C), δ, r, d0, r0, fun s s0 sr g h1 h2 a ha => ?_⟩
  have gi : (g⁻¹).1.1 ∈ unitary M2 ∧ (g⁻¹).2.1 ∈ unitary M2 := ⟨inv_unitary h1, inv_unitary h2⟩
  have mV := h.rot_dim g⁻¹ n V hV
  have mW := h.rot_dim g⁻¹ m W hW
  set V' := T.rot g⁻¹ V
  set W' := T.rot g⁻¹ W
  have p0 := Real.rpow_nonneg s0.le δ
  have key (o) : ‖∑ i, a i * B o i s V' W'‖ ≤ N * C * s ^ δ := by
    simp only [N, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [bilin xe xe' _ mV mW, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, ← mul_assoc, mul_assoc]
    have := hC (o, i, j, l) s s0 sr
    refine mul_le_mul (mul_le_mul ((ha i).trans (le_abs_self A))
      (mul_le_mul (hF j _ gi.1 gi.2) (hF' l _ gi.1 gi.2) (norm_nonneg _) (F0 j)) (by positivity) (abs_nonneg A))
      this (norm_nonneg _) (mul_nonneg (abs_nonneg A) (mul_nonneg (F0 j) (F0' l))) |>.trans_eq' ?_ |>.trans_eq ?_
    · ring
    · ring
  have ZK : ∑ i, a i • Z i s V' W' ∈ T.dim K :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hZ i s _ mV _ mW)
  rw [hl, hr]
  have e1 : ∑ i, a i * z i s V' W' + vev (∑ i, a i • Z i s V' W') = ∑ i, a i * B none i s V' W' := by
    simp [B, map_sum, mul_add, Finset.sum_add_distrib]
  have e2 (q) : t q (∑ i, a i • Z i s V' W') = ∑ i, a i * B (some q) i s V' W' := by simp [B, map_sum]
  have e3 : ℓ (T.rot g (∑ i, a i • Z i s V' W')) = ∑ q, (∑ i, a i * B (some q) i s V' W') * ℓ (T.rot g (X q)) := by
    have := l0 _ (static_rot RC h g (xt _ ZK))
    simp only [map_sub, sub_eq_zero] at this
    rw [this]
    simp only [e2]
    simp [map_sum]
  rw [e1, e3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, add_mul, add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left (key none) (norm_nonneg _)).trans_eq (by ring)) ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_mul]
  refine (mul_le_mul (key (some q)) (hG q g h1 h2) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end GoT.WardProof.Spread
