import TargetReconstruction.Cone.AlgebraHeat

/-! # The cone from the algebra

For fixed small e > 0, bound the sum of squares of the shifted momenta for
all shifts at once. The starting constant C is 3 + e. At a minimizing shift
the difference between the sum of squares and the squared mean is controlled
by the gap. To see this, vary the shift and the test vector together, then
sum over the three coordinates. The square identity in `Family.transfer`
controls the resulting gaps on the three new vectors.

While C ≥ 1 + 2e, this gives an improvement of e³/64 on the range of h.
Heat flow extends it to all vectors. A violation of the cone would allow
the improvement to repeat indefinitely for a suitable choice of e.
-/

namespace TargetReconstruction.Cone
open scoped InnerProductSpace
noncomputable section

namespace Algebra
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : Module.End ℝ E} {p : Fin 3 → Module.End ℝ E}
variable {C e : ℝ}

/-- Vary one coordinate of the parameter in the quadratic bound. -/
theorem Bound.vary (B : Bound h p C e) (m : Vec) (i : Fin 3) (d : ℝ) (x : E) :
    2 * e * d * (mean h p x i - m i * ‖h x‖^2) ≤ gap h p C e m x + e * d^2 * ‖h x‖^2 := by
  let n : Vec := fun j => m j + if j = i then d else 0
  let f : Vec → Fin 3 → ℝ := fun a j => 2 * a j * mean h p x j - a j ^ 2 * ‖h x‖ ^ 2
  have a : (∑ j, f n j) - ∑ j, f m j =
      2*d*(mean h p x i - m i * ‖h x‖^2) - d^2 * ‖h x‖^2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [f, n]; ring
    · intro j _ hji; simp [f, n, hji]
    · simp
  have b := B n x
  rw [gap_expand] at b ⊢
  unfold f at a
  linarith [congrArg (fun t => e*t) a]

theorem Family.parallelogram (F : Family h p) (C e : ℝ) (m : Vec) (x z : E) :
    gap h p C e m (x+z) + gap h p C e m (x-z) =
    2 * gap h p C e m x + 2 * gap h p C e m z := by
  obtain ⟨qs, _, _⟩ := F.tilt_props e m
  have a (u : E) : gap h p C e m u = ⟪u,diff h (tilt h p e m) (coeff C e m) u⟫_ℝ :=
    (diff_form F.hs qs u).symm
  simp only [a, map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
  ring

/-- Test at the two vectors h y ± qᵢ y with opposite changes of the ith parameter. -/
theorem Family.test (F : Family h p) (B : Bound h p C e) (m : Vec) (y : E)
    (hm : ∀ i, mean h p (h y) i = m i * ‖h (h y)‖^2) (i : Fin 3) (d : ℝ) :
    let z := tilt h p e m i y
    4 * e * d * (‖p i (h y)‖^2 - m i ^ 2 * ‖h (h y)‖^2) ≤
      gap h p C e m (h y) + gap h p C e m z + e*d^2 * (‖h (h y)‖^2 + ‖h z‖^2) := by
  let z := tilt h p e m i y
  have a := B.vary m i d (h y + z)
  have b := B.vary m i (-d) (h y - z)
  have c := F.parallelogram C e m (h y) z
  have cross : ⟪h (h y), p i z⟫_ℝ = ⟪h z,p i (h y)⟫_ℝ := by
    rw [← F.ps i, ← F.hp, F.hs, real_inner_comm]
  have t : ⟪h z,p i (h y)⟫_ℝ - m i * ⟪h (h y),h z⟫_ℝ =
      ‖p i (h y)‖^2 - m i ^ 2 * ‖h (h y)‖^2 := by
    have hz : h z = p i (h y) + (e * m i) • h (h y) := by simp [z, tilt, F.hp]
    have mi := hm i
    unfold mean at mi
    rw [hz, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mi]
    ring
  simp only [mean, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    norm_add_sq_real, norm_sub_sq_real, cross] at a b
  change _ ≤ gap h p C e m (h y) + gap h p C e m z + _
  linarith only [a,b,c,congrArg (fun r => e*d*r) t]

theorem Family.variance (F : Family h p) (B : Bound h p C e) (he : 0 ≤ e)
    (m : Vec) (y : E) (hm : ∀ i, mean h p (h y) i = m i * ‖h (h y)‖^2) (d : ℝ) :
    4 * e * d * (total p (h y) - size m * ‖h (h y)‖^2) ≤
      (3 + coeff C e m) * (gap h p C e m (h y) + e*d^2 * ‖h (h y)‖^2) := by
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ => F.test B m y hm i d
  obtain ⟨_, hq, _⟩ := F.tilt_props e m
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, hq] at a
  have b := F.transfer C e m y
  have c : total (tilt h p e m) (h y) ≤ coeff C e m * ‖h (h y)‖^2 := sub_nonneg.mp (B m (h y))
  have u := mul_le_mul_of_nonneg_left c (mul_nonneg he (sq_nonneg d))
  unfold total at u
  unfold size total
  linarith only [a, b, u]

theorem improve_scalar {A S w D r : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hw : 0 ≤ w)
    (hc : 1+2*e ≤ C) (hr : r ≤ 1) (ha : A ≤ 6) (hd : 0 ≤ D)
    (eq : D = C*w-S-e*r*w)
    (hv : 4*e*(e/8)*(S-r*w) ≤ (3+A)*(D+e*(e/8)^2*w)) :
    e^3/64 * w ≤ D := by
  have b : e*w-D ≤ S-r*w := by
    linarith [mul_le_mul_of_nonneg_right hc hw, mul_le_mul_of_nonneg_right hr hw,
      mul_le_mul_of_nonneg_right hr (mul_nonneg he.le hw)]
  have a := mul_le_mul_of_nonneg_left b (show 0 ≤ 4*e*(e/8) by positivity)
  have c := mul_le_mul_of_nonneg_right ha (show 0 ≤ D+e*(e/8)^2*w by positivity)
  have f := mul_le_mul_of_nonneg_right (show e^2 ≤ 1 by nlinarith) hd
  linarith only [a, hv, c, f, hd, show 0 ≤ e^3*w by positivity]

/-- As long as C exceeds 1+2e, the bound improves by a fixed amount. -/
theorem Family.improve (F : Family h p) (B : Bound h p C e) (he : 0 < e) (he1 : e ≤ 1)
    (hc : 1+2*e ≤ C) (hc' : C ≤ 3+e) (n : Vec) (y : E) :
    0 ≤ gap h p (C-e^3/64) e n (h y) := by
  obtain ⟨m, hr, hm⟩ := F.center (h y)
  obtain ⟨eq, le⟩ := centered C e he.le (h y) m hm n
  have ha : coeff C e m ≤ 6 := by
    unfold coeff
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ e+e^2 by positivity)]
  have i := improve_scalar he he1 (sq_nonneg _) hc hr ha (B m (h y)) eq (F.variance B he.le m y hm (e/8))
  have g := i.trans le
  unfold gap coeff at g ⊢
  linarith only [g]

/-- A vector violating the cone would give a lower bound on C incompatible with repeated improvement. -/
theorem Family.cone {T : ℝ → Module.End ℝ E} (F : Family h p) (H : HeatData h T)
    (pos : ∀ x, 0 ≤ ⟪x,h x⟫_ℝ) (tp : ∀ t ≥ 0, ∀ i x, T t (p i x) = p i (T t x))
    (x : E) : total p x ≤ ‖h x‖ ^ 2 := by
  by_contra! hx
  let w := ‖h x‖^2
  have hw : 0 < w := by unfold w; linarith [F.coarse x]
  let a := (total p x - w) / (4*w)
  have ha : 0 < a := div_pos (sub_pos.mpr hx) (by positivity)
  have ha1 : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*w)).mpr (by
    have : total p x ≤ 3*w := F.coarse x
    linarith)
  have big : (1+2*a)*w < total p x := by
    have e : a * (4*w) = total p x - w := div_mul_cancel₀ _ (by positivity)
    change w < total p x at hx
    linarith
  have floor (K : ℝ) (b : Bound h p K a) : 1+2*a ≤ K := by
    have c := b 0 x
    rw [gap_expand] at c
    simp only [Pi.zero_apply, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, Finset.sum_const_zero] at c
    exact le_of_mul_le_mul_right (big.le.trans (sub_nonneg.mp c)) hw
  let k := a^3/64
  have hk : 0 < k := by unfold k; positivity
  have step (j : ℕ) : Bound h p (3+a-j*k) a := by
    induction j with
    | zero => simpa using F.initial a ha.le
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      have hC : 3+a-j*k ≤ 3+a := sub_le_self _ (by positivity)
      exact F.extend H pos tp _ a ha.le (by change 3+a-j*k-k ≤ _; linarith)
        (F.improve ih ha ha1 (floor _ ih) hC)
  obtain ⟨j,hj⟩ := exists_nat_gt ((3+a)/k)
  have a' := (div_lt_iff₀ hk).mp hj
  linarith [floor _ (step j)]

/-- Apply the heat estimate to each direction in the real inner product space. -/
theorem from_directions {T : ℝ → Module.End ℝ E} (H : HeatData h T)
    (ps : ∀ i, (p i).IsSymmetric) (hp : ∀ i x, h (p i x) = p i (h x))
    (pp : ∀ i j x, p i (p j x) = p j (p i x))
    (tp : ∀ t ≥ 0, ∀ i x, T t (p i x) = p i (T t x))
    (pos : ∀ n, size n = 1 → ∀ x, 0 ≤ ⟪x,h x + proj p n x⟫_ℝ)
    (x : E) : total p x ≤ ‖h x‖ ^ 2 := by
  have minus (n : Vec) (hn : size n = 1) (u : E) : 0 ≤ ⟪u,h u - proj p n u⟫_ℝ := by
    have a := pos (-n) (by simpa [size] using hn) u
    simpa [proj, LinearMap.sum_apply, Finset.sum_neg_distrib, sub_eq_add_neg] using a
  have hpos (u : E) : 0 ≤ ⟪u,h u⟫_ℝ := by
    let n : Vec := ![1,0,0]
    have hn : size n = 1 := by simp [size, n, Fin.sum_univ_succ]
    have a := pos n hn u
    have b := minus n hn u
    rw [inner_add_right] at a
    rw [inner_sub_right] at b
    linarith
  have F : Family h p := by
    refine ⟨H.sym, ps, hp, pp, fun n hn => H.direction _ ?_ ?_ ?_ (pos n hn) (minus n hn)⟩
    · intro y z
      simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => by rw [ps i]
    · intro y
      simp [proj, LinearMap.sum_apply, hp]
    · intro t ht y
      simp [proj, LinearMap.sum_apply, tp t ht]
  exact F.cone H hpos tp x

end Algebra

open Algebra

/-- Commuting symmetric momenta with the directional form bounds satisfy the forward cone inequality. -/
theorem coneAlgebraNode : ConeAlgebraNode := by
  intro E _ _ h p heat hs ps hp pp zero add comm contract _ deriv pos x
  letI := InnerProductSpace.rclikeToReal ℂ E
  let H := h.restrictScalars ℝ
  let P := fun i => (p i).restrictScalars ℝ
  let T := fun t => (heat t).restrictScalars ℝ
  have flow : HeatData H T := by
    constructor
    · intro y z
      exact congrArg Complex.re (hs y z)
    · unfold T; rw [zero]; rfl
    · intro s hs' t ht
      unfold T; rw [add s hs' t ht]; rfl
    · intro s hs' y
      exact DFunLike.congr_fun (comm s hs').1.eq y
    · exact contract
    · exact deriv
  refine from_directions (p := P) flow ?_ ?_ ?_ ?_ ?_ x
  · intro i y z
    exact congrArg Complex.re (ps i y z)
  · intro i y
    exact DFunLike.congr_fun (hp i).eq y
  · intro i j y
    exact DFunLike.congr_fun (pp i j).eq y
  · intro s hs' i y
    exact DFunLike.congr_fun ((comm s hs').2 i).eq y
  · intro n hn y
    have b := pos n hn y
    simp only [Complex.coe_smul] at b
    simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply]
    exact b

end
end TargetReconstruction.Cone
