import WardLib.ShortPair
import XuGap.EuclideanSite
import XuGap.SpacelikeTrace

noncomputable section

open scoped ComplexConjugate InnerProductSpace

open Complex Matrix Filter Topology

/-! Field `trace` of `AngularSheet` (T10), for a current that is given by an odd field `V` of dimension 7.
`K` is what the word of `V` with `φb` gives at the point `x₀`. -/

namespace GoT.WardLib.SheetTrace

open GoT Ward GoT.WardLib.ShortPair

/-- The number coefficient of an odd and an even field is zero, by the rotation `(-1, -1)`. -/
theorem number_zero {T : Theory} (hT : Core T) {n m : ℕ} (S : T.ShortDistance n m) {V W : T.L} (hV : V ∈ T.dim n)
    (hW : W ∈ T.dim m) (o : T.par V = -V ∧ T.par W = W ∨ T.par V = V ∧ T.par W = -W) (s : ℝ) (x : E4) :
    S.cAt V W s x = 0 := by
  have one : (-1 : SL2).1 = -1 := by simp
  have mem : (-1 : SL2).1 ∈ unitary M2 := by rw [one]; exact (-1 : unitary M2).2
  have e (y : E4) : euc y = (-1 : SL2).1 * euc y * ((-1 : SL2).1)ᵀ := by rw [one]; simp
  have a := (S.covariant (-1) (-1) mem mem ((s / 2) • x) (-((s / 2) • x)) _ _ (e _) (e _) V hV W hW).1
  change S.c _ _ (T.par V) (T.par W) = _ at a
  change S.c ((s / 2) • x) (-((s / 2) • x)) V W = 0
  rcases o with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] at a <;>
    simp only [map_neg, LinearMap.neg_apply] at a <;> linear_combination (-1 / 2 : ℂ) * a

theorem trace {T : Theory} (hT : Core T) (SO : Ward.ShortOperator) (PD : Ward.PairDictionary) {M : Model T}
    {n m : ℕ} (hn : 10 ≤ n) (hm : 10 ≤ m) (S : T.ShortDistance n m) (x₀ : XuGap.UnitSphere₃) (h0 : x₀.val 0 = 0)
    (u : XuGap.WeylPair) (V : T.L) (hV : V ∈ T.dim 7) (odd : T.par V = -V) (hr : M.F.rayCurrent u = lab T V 0)
    (K : ℝ → Lab T) (hK : ∀ᶠ t in atTop, K t =
      lab T (S.dAt V T.φb (Real.exp (-t)) x₀.val + S.dAt T.φb V (Real.exp (-t)) x₀.val) 0) :
    Nonempty (XuGap.SpacelikeTrace M.C (XuGap.halfSite x₀) M.s u K) := by
  have hx := XuGap.halfSite_norm h0
  have pe : T.par T.φb = T.φb := (hT.φ_scalar _).2
  have w : (2 : ℝ) • XuGap.spaceVector (XuGap.halfSite x₀) = x₀.val := by
    rw [XuGap.halfSite_image h0, smul_smul]; norm_num
  have fn : T.φb ∈ T.dim n := hT.dim_mono (by omega) hT.φ_dim.2
  have fm : T.φb ∈ T.dim m := hT.dim_mono (by omega) hT.φ_dim.2
  have vn : V ∈ T.dim n := hT.dim_mono (by omega) hV
  have vm : V ∈ T.dim m := hT.dim_mono (by omega) hV
  obtain ⟨-, P2, -, -⟩ := PD T hT M
  obtain ⟨C, δ, r, N, d0, r0, H⟩ := pair_op (M := M) hT SO PD S vn fm hx
  obtain ⟨C', δ', r', N', d0', r0', H'⟩ := pair_op (M := M) hT SO PD S fn vm hx
  rw [w] at H H'
  have z := fun s => number_zero hT S vn fm (.inl ⟨odd, pe⟩) s x₀.val
  have z' := fun s => number_zero hT S fn vm (.inr ⟨pe, odd⟩) s x₀.val
  simp only [z, z', zero_smul, zero_add] at H H'
  choose! R Rn hR using H
  choose! R' Rn' hR' using H'
  have ev {r : ℝ} (hr : 0 < r) : ∀ᶠ t in atTop, Real.exp (-t) ≤ r := by
    filter_upwards [eventually_ge_atTop (-Real.log r)] with t ht
    rw [← Real.le_log_iff_exp_le hr]; linarith
  let k := N + N'
  refine ⟨⟨k, fun t => M.J.lower (k - N) (R (Real.exp (-t))) + M.J.lower (k - N') (R' (Real.exp (-t))),
    ⟨|C| + |C'|, min δ δ', lt_min d0 d0', ?_⟩, ?_⟩⟩
  · filter_upwards [ev r0, ev r0', eventually_ge_atTop 0] with t a a' ht
    have e (δ₁ : ℝ) (m : min δ δ' ≤ δ₁) (C : ℝ) : C * Real.exp (-t) ^ δ₁ ≤ |C| * Real.exp (-(min δ δ') * t) := by
      rw [← Real.exp_mul]
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg C))
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((M.J.lower_cost _ _).trans ((Rn _ (Real.exp_pos _) a).trans (e _ (min_le_left _ _) _)))
      ((M.J.lower_cost _ _).trans ((Rn' _ (Real.exp_pos _) a').trans (e _ (min_le_right _ _) _))))
  · filter_upwards [ev r0, ev r0', hK] with t a a' hk c hc
    have l : M.J.restore k (M.J.lower (k - N) (R (Real.exp (-t))) + M.J.lower (k - N') (R' (Real.exp (-t)))) c =
        M.J.restore N (R (Real.exp (-t))) c + M.J.restore N' (R' (Real.exp (-t))) c := by
      rw [← M.J.raise_to _ (Nat.le_add_right N N') hc, ← M.J.raise_to _ (Nat.le_add_left N' N) hc]
      exact congrFun ((M.J.restore k).map_add _ _) c
    have f (A B : T.L) : M.C.full (lab T (A + B) 0) c = T.block c A + T.block c B := by
      have q (U : T.L) : M.C.full (lab T U 0) c = T.block c U := by rw [P2 U 0 c hc, zero_smul, add_zero]
      rw [← q, ← q, show lab T (A + B) 0 = lab T A 0 + lab T B 0 by rw [LabRot.lab_add, add_zero], map_add]; rfl
    rw [l, hk, f, hr]
    refine (congrArg₂ (· + ·) (hR _ (Real.exp_pos _) a c hc) (hR' _ (Real.exp_pos _) a' c hc)).trans ?_
    abel

end GoT.WardLib.SheetTrace
