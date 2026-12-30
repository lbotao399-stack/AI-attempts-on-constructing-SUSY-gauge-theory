import LatticeDag.Neutral.Number
import LatticeDag.PointProducts

/-! `NeutralExpansion` from the expansion with prescribed orders. The kernel of order 12 for the pair `(6,6)` is changed by terms that
vanish like a power of the distance: the number becomes the two-point function, the invariant part of the coefficient of `φφ` becomes
neutral. Beyond a fixed distance the coefficient is set to zero. -/

noncomputable section

open scoped ComplexConjugate SchwartzMap InnerProductSpace Topology
open Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi MeasureTheory
open LatticeDag LatticeDag.Ring LatticeDag.Sectors

namespace LatticeDag.NeutralExp

variable {T : Theory}

/-- `LatticeDag.Ring.shortDistance` with the coefficients shown. -/
theorem shortDistance' {n m : ℕ} (K : Kernel T n m) (hK : K.Energy) (h1 : ∀ V, ∃ b, IsPoint T V b)
    (h2 : ∀ V W x y, x ≠ y → x 0 = 0 → y 0 = 0 → ∃ B, IsPair T V W x y B) :
    ∃ S : T.ShortDistance n m, S.c = K.c ∧ S.D = K.D := by
  obtain ⟨weight, δ, r, δ0, r0, hr⟩ := hK
  have le κ : Shape κ (min (K.r₀ κ) (r κ)) ⊆ Shape κ (K.r₀ κ) := shape_mono (min_le_left _ _)
  refine ⟨{ order := K.order, weight := weight, δ := δ, δ_pos := δ0, c := K.c, D := K.D, D_mem := K.D_mem
            r₀ := fun κ => min (K.r₀ κ) (r κ), r₀_pos := fun κ => lt_min (K.r₀_pos κ) (r0 κ)
            covariant := K.covariant, remainder := ?_, growth := ?_, continuous := ?_ }, rfl, rfl⟩
  · intro κ V hV W hW
    obtain ⟨C, hC⟩ := hr κ V hV W hW
    refine ⟨C, fun x y p x0 y0 f g e hf hg he v w s hs => ?_⟩
    obtain ⟨b, hb⟩ := h1 (K.D x y V W)
    obtain ⟨B, hB⟩ := h2 V W x y p.1 x0 y0
    have lim := (((hB f g hf hg v w).sub_const (K.c x y V W * ⟪(w : T.H), (v : T.H)⟫_ℂ)).sub (hb e he v w)).norm
    have bd := hC x y (shape_mono (min_le_right _ _) p) x0 y0 B b hB hb v w
    refine (lim.eventually_le_const (lt_add_of_le_of_pos bd hs)).mono fun j hj => ?_
    simpa only [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right] using hj
  · intro κ V hV W hW ℓ
    obtain ⟨C, N, h⟩ := K.growth κ V hV W hW ℓ
    exact ⟨C, N, fun x y p => h x y (le κ p)⟩
  · intro κ V hV W hW ℓ
    exact ⟨(K.continuous κ V hV W hW ℓ).1.mono (le κ), (K.continuous κ V hV W hW ℓ).2.mono (le κ)⟩

theorem pow_weaken {a C d : ℝ} {K K' : ℕ} (d0 : 0 < d) (d1 : d ≤ 1) (h : a ≤ C / d ^ K) (k : K ≤ K') : a ≤ |C| / d ^ K' := by
  refine h.trans ?_
  exact (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_of_le_one d0.le d1 k))

theorem rpow_weaken {C d δ δ' : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (k : δ' ≤ δ) : C * d ^ δ ≤ |C| * d ^ δ' :=
  mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_ge d0 d1 k) (Real.rpow_nonneg d0.le _) (abs_nonneg _)

/-- The changed kernel. `Z` is the part of the coefficient of `φφ` that is taken away. -/
def change (K : Kernel T 6 6) (hφ : T.φ ∈ T.dim 6) (inv : ∀ g, T.rot g T.φ = T.φ) (ξ : ℂ) (l : T.L →ₗ[ℂ] ℂ)
    (li : ∀ g V, l (T.rot g V) = l V) (Z : Module.End ℂ T.L) (Zd : ∀ n, ∀ V ∈ T.dim n, Z V ∈ T.dim n)
    (Z1 : ∀ g V, Z (T.rot g V) = Z V) (Z2 : ∀ g V, T.rot g (Z V) = Z V) (ρ : ℝ) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1) :
    Kernel T 6 6 where
  order := K.order
  c x y := K.c x y + (ξ - K.c x y T.φ T.φ) • l.smulRight l
  D x y := if dist x y ≤ ρ then K.D x y - (l.smulRight l).compr₂ (LinearMap.toSpanSingleton ℂ T.L (Z (K.D x y T.φ T.φ))) else 0
  D_mem x y V hV W hW := by
    split_ifs
    · exact sub_mem (K.D_mem x y V hV W hW) (Submodule.smul_mem _ _ (Zd _ _ (K.D_mem x y _ hφ _ hφ)))
    · exact zero_mem _
  r₀ κ := min (K.r₀ κ) ρ
  r₀_pos κ := lt_min (K.r₀_pos κ) ρ0
  growth κ V hV W hW ℓ := by
    obtain ⟨C1, K1, h1⟩ := K.growth κ V hV W hW ℓ
    obtain ⟨C2, K2, h2⟩ := K.growth κ _ hφ _ hφ (ℓ ∘ₗ Z)
    refine ⟨|C1| + ‖l V * l W‖ * (‖ξ‖ + |C2|), K1 + K2, fun x y p => ?_⟩
    have d0 : 0 < dist x y := dist_pos.mpr p.1
    have dρ : dist x y ≤ ρ := p.2.1.trans (min_le_right _ _)
    have d1 : dist x y ≤ 1 := dρ.trans ρ1
    have p' := shape_mono (min_le_left _ ρ) p
    obtain ⟨a1, b1⟩ := h1 x y p'
    obtain ⟨a2, b2⟩ := h2 x y p'
    have a1 := pow_weaken d0 d1 a1 (Nat.le_add_right K1 K2)
    have b1 := pow_weaken d0 d1 b1 (Nat.le_add_right K1 K2)
    have a2 := pow_weaken d0 d1 a2 (Nat.le_add_left K2 K1)
    have b2 := pow_weaken d0 d1 b2 (Nat.le_add_left K2 K1)
    have one : (1 : ℝ) ≤ 1 / dist x y ^ (K1 + K2) := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ d0.le d1
    have cξ : ‖ξ‖ ≤ ‖ξ‖ / dist x y ^ (K1 + K2) := by
      rw [div_eq_mul_one_div]; exact le_mul_of_one_le_right (norm_nonneg _) one
    constructor
    · have e : (K.c x y + (ξ - K.c x y T.φ T.φ) • l.smulRight l) V W =
          K.c x y V W + (l V * l W) * (ξ - K.c x y T.φ T.φ) := by simp; ring
      rw [e]
      calc _ ≤ ‖K.c x y V W‖ + ‖l V * l W‖ * (‖ξ‖ + ‖K.c x y T.φ T.φ‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul]
            gcongr
            exact norm_sub_le _ _
        _ ≤ |C1| / dist x y ^ (K1 + K2) + ‖l V * l W‖ *
            (‖ξ‖ / dist x y ^ (K1 + K2) + |C2| / dist x y ^ (K1 + K2)) := by gcongr
        _ = _ := by ring
    · rw [if_pos dρ]
      have e : ℓ ((K.D x y - (l.smulRight l).compr₂ (LinearMap.toSpanSingleton ℂ T.L (Z (K.D x y T.φ T.φ)))) V W) =
          ℓ (K.D x y V W) - (l V * l W) * (ℓ ∘ₗ Z) (K.D x y T.φ T.φ) := by simp
      rw [e]
      calc _ ≤ ‖ℓ (K.D x y V W)‖ + ‖l V * l W‖ * ‖(ℓ ∘ₗ Z) (K.D x y T.φ T.φ)‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ |C1| / dist x y ^ (K1 + K2) + ‖l V * l W‖ *
            (‖ξ‖ / dist x y ^ (K1 + K2) + |C2| / dist x y ^ (K1 + K2)) := by
              gcongr
              exact b2.trans (le_add_of_nonneg_left (by positivity))
        _ = _ := by ring
  continuous κ V hV W hW ℓ := by
    have s : Shape κ (min (K.r₀ κ) ρ) ⊆ Shape κ (K.r₀ κ) := shape_mono (min_le_left _ _)
    obtain ⟨a1, b1⟩ := K.continuous κ V hV W hW ℓ
    obtain ⟨a2, b2⟩ := K.continuous κ _ hφ _ hφ (ℓ ∘ₗ Z)
    constructor
    · refine ((a1.mono s).add ((continuousOn_const (c := l V * l W)).mul ((continuousOn_const (c := ξ)).sub (a2.mono s)))).congr
        fun p _ => ?_
      simp; ring
    · refine ((b1.mono s).sub ((continuousOn_const (c := l V * l W)).mul (b2.mono s))).congr fun p hp => ?_
      have dρ : dist p.1 p.2 ≤ ρ := hp.2.1.trans (min_le_right _ _)
      simp only [if_pos dρ]
      simp
  covariant A B hA hB x y x' y' hx hy V hV W hW := by
    obtain ⟨a, b⟩ := K.covariant A B hA hB x y x' y' hx hy V hV W hW
    obtain ⟨a', b'⟩ := K.covariant A B hA hB x y x' y' hx hy _ hφ _ hφ
    rw [inv] at a' b'
    constructor
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, li, a, a']
    · rw [dist_rot hx hy]
      split_ifs
      · simp only [LinearMap.sub_apply, LinearMap.compr₂_apply, LinearMap.smulRight_apply, LinearMap.toSpanSingleton_apply,
          LinearMap.smul_apply, li, b, b', Z1, map_sub, map_smul, Z2]
      · simp

theorem change_c (K : Kernel T 6 6) {hφ inv ξ l li Z Zd Z1 Z2 ρ ρ0 ρ1} (x y V W) :
    (change K hφ inv ξ l li Z Zd Z1 Z2 ρ ρ0 ρ1).c x y V W = K.c x y V W + (l V * l W) * (ξ - K.c x y T.φ T.φ) := by
  simp [change]; ring

theorem change_D (K : Kernel T 6 6) {hφ inv ξ l li Z Zd Z1 Z2 ρ ρ0 ρ1} (x y V W) (h : dist x y ≤ ρ) :
    (change K hφ inv ξ l li Z Zd Z1 Z2 ρ ρ0 ρ1).D x y V W = K.D x y V W - (l V * l W) • Z (K.D x y T.φ T.φ) := by
  simp [change, if_pos h]

theorem change_far (K : Kernel T 6 6) {hφ inv ξ l li Z Zd Z1 Z2 ρ ρ0 ρ1} (x y V W) (h : ¬ dist x y ≤ ρ) :
    (change K hφ inv ξ l li Z Zd Z1 Z2 ρ ρ0 ρ1).D x y V W = 0 := by
  simp [change, if_neg h]

/-- The changed kernel has the same remainder up to constants, if the changes are small. -/
theorem change_energy (h : Base T) (K : Kernel T 6 6) (hK : K.Energy) {hφ inv ξ l li Z Zd Z1 Z2 ρ ρ0 ρ1}
    (num : ∃ δ : ℝ, 0 < δ ∧ ∀ κ, ∃ C r : ℝ, 0 < r ∧ ∀ x y, (x, y) ∈ Shape κ r → ‖ξ - K.c x y T.φ T.φ‖ ≤ C * dist x y ^ δ)
    (small : ∀ (δ : ℝ) (r : ℝ → ℝ) (weight : ℕ), (∀ κ, ∀ V ∈ T.dim 6, ∀ W ∈ T.dim 6, ∃ C : ℝ, ∀ x y,
        (x, y) ∈ Shape κ (r κ) → x 0 = 0 → y 0 = 0 →
        ∀ B b, IsPair T V W x y B → IsPoint T (K.D x y V W) b → ∀ v w : T.U.smooth,
          ‖B w v - K.c x y V W * ⟪(w : T.H), (v : T.H)⟫_ℂ - b w v‖ ≤
            C * dist x y ^ δ * ‖(T.U.energy weight w : T.H)‖ * ‖(T.U.energy weight v : T.H)‖) →
      ∀ κ (ℓ : T.L →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ (r κ) → x 0 = 0 → y 0 = 0 →
        ‖ℓ (Z (K.D x y T.φ T.φ))‖ ≤ C * dist x y ^ δ) :
    (change K hφ inv ξ l li Z Zd Z1 Z2 ρ ρ0 ρ1).Energy := by
  obtain ⟨weight, δ, r, δ0, r0, hr⟩ := hK
  obtain ⟨δ', δ0', hn⟩ := num
  choose C2 r2 r20 h2 using hn
  obtain ⟨N, C, Φ, bd, pt, -⟩ := forms h
  obtain ⟨d, b, c, hb, hc⟩ := Avg.coords h K.order
  let M := weight + ∑ i, N (b i)
  have E0 (k : ℕ) (hk : k ≤ M) (v : T.U.smooth) : ‖(T.U.energy k v : T.H)‖ ≤ ‖(T.U.energy M v : T.H)‖ := energy_mono h.spectrum hk v
  have En (v : T.U.smooth) : ‖(v : T.H)‖ ≤ ‖(T.U.energy M v : T.H)‖ := by
    have := E0 0 (Nat.zero_le _) v
    rwa [Point.energy_zero] at this
  refine ⟨M, min δ δ', fun κ => min (r κ) (min (r2 κ) ρ), lt_min δ0 δ0', fun κ => lt_min (r0 κ) (lt_min (r20 κ) ρ0),
    fun κ V hV W hW => ?_⟩
  obtain ⟨C1, h1⟩ := hr κ V hV W hW
  choose C3 h3 using fun i => small δ r weight hr κ (c i)
  refine ⟨|C1| + ‖l V * l W‖ * (|C2 κ| + ∑ i, |C3 i| * |C (b i)|), fun x y p x0 y0 B b' hB hb' v w => ?_⟩
  have p1 := shape_mono (min_le_left _ _) p
  have p2 := shape_mono ((min_le_right _ _).trans (min_le_left _ _)) p
  have d0 : 0 < dist x y := dist_pos.mpr p.1
  have dρ : dist x y ≤ ρ := p.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have d1 : dist x y ≤ 1 := dρ.trans ρ1
  rw [change_D K x y V W dρ] at hb'
  rw [change_c]
  set X := Z (K.D x y T.φ T.φ)
  set q := ⟪(w : T.H), (v : T.H)⟫_ℂ
  set EE := ‖(T.U.energy M w : T.H)‖ * ‖(T.U.energy M v : T.H)‖
  have hq : ‖q‖ ≤ EE := (norm_inner_le_norm _ _).trans (mul_le_mul (En w) (En v) (norm_nonneg _) (norm_nonneg _))
  have hb'' : IsPoint T (K.D x y V W) fun w v => b' w v + (l V * l W) * Φ X w v := by
    intro e he v w
    refine ((hb' e he v w).add ((pt X e he v w).const_mul (l V * l W))).congr fun j => ?_
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul,
      inner_sub_right, inner_smul_right]
    ring
  have a1 := h1 x y p1 x0 y0 B _ hB hb'' v w
  have a2 := h2 κ x y p2
  -- the field of the part taken away
  have a3 : ‖Φ X w v‖ ≤ (∑ i, |C3 i| * |C (b i)|) * dist x y ^ min δ δ' * EE := by
    have xe : X = ∑ i, c i X • b i := hc X (Zd _ _ (K.D_mem x y _ hφ _ hφ))
    have : Φ X w v = ∑ i, c i X * Φ (b i) w v := by
      conv_lhs => rw [xe]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [this, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    have k1 : ‖c i X‖ ≤ |C3 i| * dist x y ^ min δ δ' := (h3 i x y p1 x0 y0).trans (rpow_weaken d0 d1 (min_le_left _ _))
    have ki : N (b i) ≤ M := (Finset.single_le_sum (f := fun i => N (b i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
    have k2 : ‖Φ (b i) w v‖ ≤ |C (b i)| * EE := by
      refine (bd _ _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self _) (mul_le_mul (E0 _ ki w) (E0 _ ki v) (norm_nonneg _) (norm_nonneg _))
        (by positivity) (abs_nonneg _)
    calc _ ≤ |C3 i| * dist x y ^ min δ δ' * (|C (b i)| * EE) :=
          mul_le_mul k1 k2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have a1' : ‖B w v - K.c x y V W * q - (b' w v + (l V * l W) * Φ X w v)‖ ≤ |C1| * dist x y ^ min δ δ' * EE := by
    refine a1.trans ?_
    rw [mul_assoc _ ‖_‖]
    exact mul_le_mul (rpow_weaken d0 d1 (min_le_left _ _))
      (mul_le_mul (E0 _ (Nat.le_add_right _ _) w) (E0 _ (Nat.le_add_right _ _) v) (norm_nonneg _) (norm_nonneg _))
      (by positivity) (by positivity)
  have a2' : ‖ξ - K.c x y T.φ T.φ‖ ≤ |C2 κ| * dist x y ^ min δ δ' := a2.trans (rpow_weaken d0 d1 (min_le_right _ _))
  have e : B w v - (K.c x y V W + (l V * l W) * (ξ - K.c x y T.φ T.φ)) * q - b' w v =
      (B w v - K.c x y V W * q - (b' w v + (l V * l W) * Φ X w v)) +
        (l V * l W) * (Φ X w v - (ξ - K.c x y T.φ T.φ) * q) := by ring
  rw [e, mul_assoc _ ‖(T.U.energy M w : T.H)‖]
  calc _ ≤ |C1| * dist x y ^ min δ δ' * EE + ‖l V * l W‖ * ((∑ i, |C3 i| * |C (b i)|) * dist x y ^ min δ δ' * EE +
        |C2 κ| * dist x y ^ min δ δ' * EE) := by
        refine (norm_add_le _ _).trans (add_le_add a1' ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a3 ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_mul a2' hq (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The neutral expansion** for one theory. -/
theorem neutral_of_kernel (h : Base T) (m : Multiplet T) {ch : Module.End ℂ T.L} (hc : ChargeSymmetry T ch) {ω : Word T.L → ℂ}
    (sw : EuclideanOf T ω) (one : ω [] = 1) (cent : ∀ (V : T.L) (f : Test), HasCompactSupport f → ω [(V, f)] = 0) {ξ : ℂ}
    (tw : TwoPoint T ξ) (pp : ∀ V W x y, x ≠ y → x 0 = 0 → y 0 = 0 → ∃ B, IsPair T V W x y B)
    (K : Kernel T 6 6) (ho : K.order = 12) (hK : K.Euclidean ω) (hE : K.Energy) :
    ∃ S : T.ShortDistance 6 6, (∀ x y, S.c x y T.φ T.φ = ξ) ∧
      ∃ (A : ℝ → T.L) (k : ℕ), (∀ t, A t ∈ neutral T ch) ∧
        (∀ t, 0 < t → S.D (pair t) (-pair t) T.φ T.φ - A t ∈ T.nonscalar) ∧
        ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ t, 0 < t → t ≤ 1 → ‖ℓ (A t)‖ ≤ C / t ^ k := by
  classical
  have hφ := m.φ_dim.1
  have inv (g) : T.rot g T.φ = T.φ := (m.φ_scalar g).1
  obtain ⟨p, hp, p1, p2, p3, pd⟩ := scalarPart h
  have cp (V) := ch_scalar hp hc.rot V
  have φ0 : T.φ ≠ 0 := fun e => m.F_ne (by simp [Theory.F, Theory.lam, e])
  -- an invariant functional that is one on `φ`
  obtain ⟨l0, hl0⟩ : ∃ l0 : T.L →ₗ[ℂ] ℂ, l0 T.φ ≠ 0 := by
    by_contra! hn
    exact φ0 ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp hn)
  let l : T.L →ₗ[ℂ] ℂ := (l0 T.φ)⁻¹ • (l0 ∘ₗ p)
  have l1 : l T.φ = 1 := by simp [l, p3 _ inv, hl0]
  have li (g V) : l (T.rot g V) = l V := by simp [l, p1]
  -- the average over the charge and the rest
  let Q : Module.End ℂ T.L := (1 / 4 : ℂ) • (1 + ch + ch * ch + ch * (ch * ch)) * p
  have Qv (V) : Q V = (1 / 4 : ℂ) • (p V + ch (p V) + ch (ch (p V)) + ch (ch (ch (p V)))) := by simp [Q]
  let Z : Module.End ℂ T.L := p - Q
  have Zv (V) : Z V = p V - Q V := rfl
  have Q2 (g V) : T.rot g (Q V) = Q V := by simp only [Qv, map_smul, map_add, ← hc.rot, p2]
  have Qd (n) : ∀ V ∈ T.dim n, Q V ∈ T.dim n := fun V hV => by
    have a := pd n V hV
    have b := hc.dim _ _ a
    have c := hc.dim _ _ b
    rw [Qv]
    exact Submodule.smul_mem _ _ (add_mem (add_mem (add_mem a b) c) (hc.dim _ _ c))
  have Qch (V) : ch (Q V) = Q V := by
    have k : ch (ch (ch (ch (p V)))) = p V := by simpa [pow_succ] using LinearMap.congr_fun hc.order (p V)
    simp only [Qv, map_smul, map_add, k]
    congr 1; abel
  have Zd (n) : ∀ V ∈ T.dim n, Z V ∈ T.dim n := fun V hV => sub_mem (pd n V hV) (Qd n V hV)
  have Z1 (g V) : Z (T.rot g V) = Z V := by simp only [Zv, Qv, p1]
  have Z2 (g V) : T.rot g (Z V) = Z V := by rw [Zv, map_sub, p2, Q2]
  -- the rest is a function of `X - ch X`
  let R : Module.End ℂ T.L := (1 / 4 : ℂ) • ((3 : ℂ) • 1 + (2 : ℂ) • ch + ch * ch) * p
  have ZR (V) : Z V = R (V - ch V) := by
    simp only [Zv, Qv, R, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply, map_sub, ← cp]
    module
  have num := number_small sw one cent tw hφ inv K hK
  let ρ := min (K.r₀ (1 / 2)) 1
  have ρ0 : 0 < ρ := lt_min (K.r₀_pos _) one_pos
  have en : (change K hφ inv ξ l li Z Zd Z1 Z2 ρ ρ0 (min_le_right _ _)).Energy := by
    refine change_energy h K hE num fun δ r weight hr κ ℓ => ?_
    obtain ⟨C, hC⟩ := ch_small h hc hφ K (pp _ _) hr κ (ℓ ∘ₗ R)
    refine ⟨C, fun x y q x0 y0 => ?_⟩
    rw [ZR]; exact hC x y q x0 y0
  obtain ⟨N, C, Φ, -, pt, -⟩ := forms h
  obtain ⟨S, Sc, SD⟩ := shortDistance' _ en (fun V => ⟨_, pt V⟩) pp
  refine ⟨S, fun x y => ?_, fun t => if dist (pair t) (-pair t) ≤ ρ then Q (K.D (pair t) (-pair t) T.φ T.φ) else 0, ?_⟩
  · rw [Sc, change_c, l1]; ring
  -- one power for all linear coordinates
  obtain ⟨d, b, c, hb, hcd⟩ := Avg.coords h 12
  have mem (t) : Q (K.D (pair t) (-pair t) T.φ T.φ) ∈ T.dim 12 := Qd _ _ (ho ▸ K.D_mem _ _ _ hφ _ hφ)
  choose C' k hk using fun i => K.growth (1 / 2) _ hφ _ hφ (c i ∘ₗ Q)
  refine ⟨∑ i, k i, fun t => ?_, fun t t0 => ?_, fun ℓ => ⟨∑ i, |C' i| * ‖ℓ (b i)‖, fun t t0 t1 => ?_⟩⟩
  · dsimp only
    split_ifs
    · exact ⟨mem t, fun g => Q2 g _, Qch _⟩
    · exact zero_mem _
  · dsimp only
    rw [SD]
    split_ifs with hd
    · rw [change_D K _ _ _ _ hd, l1, one_mul, one_smul, Zv, sub_sub, sub_add_cancel]
      exact sub_scalar hp _
    · rw [change_far K _ _ _ _ hd, sub_zero]; exact zero_mem _
  · have pos : 0 ≤ (∑ i, |C' i| * ‖ℓ (b i)‖) / t ^ (∑ i, k i) := by positivity
    dsimp only
    split_ifs with hd
    · set e : E4 := EuclideanSpace.single 1 1
      have pe : pair t = (t / 2) • e := by
        simp only [pair, e]
        ext i
        by_cases hi : i = 1 <;> simp [hi]
      have dt : dist (pair t) (-pair t) = t := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, pe, smul_smul, norm_smul]
        simp [e, abs_of_pos t0]; ring
      have sh : (pair t, -pair t) ∈ Shape (1 / 2) (K.r₀ (1 / 2)) := by
        rw [dt] at hd
        rw [pe]
        exact WardProof.MeanCoefficient.shape (by simp [e]) _ t0 (hd.trans (min_le_left _ _))
      have v : ℓ (Q (K.D (pair t) (-pair t) T.φ T.φ)) = ∑ i, c i (Q (K.D (pair t) (-pair t) T.φ T.φ)) * ℓ (b i) := by
        conv_lhs => rw [hcd _ (mem t)]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [v, Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have a := (hk i _ _ sh).2
      rw [dt] at a
      have a := pow_weaken t0 t1 a (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans (le_of_eq ?_)
      ring
    · rw [map_zero, norm_zero]; exact pos

end LatticeDag.NeutralExp
