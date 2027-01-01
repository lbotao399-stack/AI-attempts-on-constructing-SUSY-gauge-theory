import TargetReconstruction.TargetCutoffs.Nodes

/-! # Sums of Schwartz functions over even and odd translates of the lattice -/

namespace TargetReconstruction
open Paper Filter
open scoped SchwartzMap
noncomputable section

private def periodVec (d : ℝ) (m : Fin 4 → ℤ) : Space :=
  d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)

private def wrapWeight (z : Space) : ℝ := ((1 + ‖z‖) ^ 5)⁻¹

private lemma wrapWeight_summable {d : ℝ} (hd : 0 < d) (y : Space) :
    Summable fun m => wrapWeight (y + periodVec d m) := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let D := (Units.mk0 d hd.ne') • B
  let L := Submodule.span ℤ (Set.range D)
  have hL : Module.finrank ℤ L < 5 := by
    rw [ZLattice.rank ℝ L]
    simp
  have hs : Summable fun z : L => wrapWeight (y + z.val) := by
    refine Summable.of_norm_bounded_eventually (ZLattice.summable_norm_sub_inv_pow L 5 hL (-y)) ?_
    have he : ∀ᶠ z : L in cofinite, (z : Space) ≠ -y :=
      (Set.Subsingleton.finite fun _ ha _ hb => Subtype.ext ((not_ne_iff.mp ha).trans (not_ne_iff.mp hb).symm))
    filter_upwards [he] with z hz
    rw [wrapWeight, Real.norm_of_nonneg (by positivity), add_comm y, ← sub_neg_eq_add (z : Space) y, ← inv_pow]
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    apply pow_le_pow_left₀ (by positivity)
    apply inv_anti₀ hpos
    exact le_add_of_nonneg_left zero_le_one
  have hm (m : Fin 4 → ℤ) : periodVec d m ∈ L := by
    have e : periodVec d m = ∑ i, m i • D i := by
      unfold periodVec
      rw [← B.sum_repr (WithLp.toLp 2 fun i => (m i : ℝ)), Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Module.Basis.smul_apply, smul_comm (m i), ← Int.cast_smul_eq_zsmul ℝ]
      rfl
    rw [e]
    exact L.sum_mem fun i _ => L.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  refine hs.comp_injective (i := fun m => (⟨periodVec d m, hm m⟩ : L)) ?_
  intro m n h
  have e := smul_right_injective Space hd.ne' (congrArg Subtype.val h)
  funext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun z : Space => z i) e)

private def wrapTerm (d : ℝ) (b : Bool) (y : Space) (f : Test) (m : Fin 4 → ℤ) : ℂ :=
  if decide (Even (∑ μ, m μ)) = b then f (y + periodVec d m) else 0

private def wrapBound (f : Test) : ℝ :=
  2 ^ 5 * (Finset.Iic (5, 0)).sup (schwartzSeminormFamily ℂ Space ℂ) f

private lemma wrapTerm_le (d : ℝ) (b : Bool) (y : Space) (f : Test) (m : Fin 4 → ℤ) :
    ‖wrapTerm d b y f m‖ ≤ wrapWeight (y + periodVec d m) * wrapBound f := by
  refine le_trans (b := ‖f (y + periodVec d m)‖) ?_ ?_
  · unfold wrapTerm
    split <;> simp
  rw [wrapWeight, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  simpa using!
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (5, 0)) (k := 5) (n := 0) le_rfl le_rfl f (y + periodVec d m)

private lemma wrapTerm_summable {d : ℝ} (hd : 0 < d) (b : Bool) (y : Space) (f : Test) :
    Summable (wrapTerm d b y f) :=
  Summable.of_norm_bounded ((wrapWeight_summable hd y).mul_right (wrapBound f)) (wrapTerm_le d b y f)

/-- Each parity sum is linear in the test function. -/
theorem wrappedLinear : WrappedLinear := by
  intro d b y hd
  constructor
  · intro f g
    refine Eq.trans ?_ ((wrapTerm_summable hd b y f).tsum_add (wrapTerm_summable hd b y g))
    unfold wrapped
    apply tsum_congr
    intro m
    simp [wrapTerm, periodVec, ite_add_ite]
  · intro r f
    rw [wrapped, wrapped, ← tsum_mul_left]
    apply tsum_congr
    intro m
    simp [mul_ite]

/-- The fifth order decay bound controls the parity sum by Schwartz seminorms. -/
theorem wrappedContinuous : WrappedContinuous := by
  intro d b y hd
  obtain ⟨ha, hs⟩ := wrappedLinear d b y hd
  refine (SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ) (fun f : Test => wrapped d b f y) ha hs ?_).continuous
  refine ⟨Finset.Iic (5, 0), (∑' m, wrapWeight (y + periodVec d m)) * 2 ^ 5, ?_, fun f => ?_⟩
  · unfold wrapWeight
    positivity
  have h := (wrapTerm_summable hd b y f).norm
  refine (norm_tsum_le_tsum_norm h).trans ?_
  refine (h.tsum_le_tsum (wrapTerm_le d b y f) ((wrapWeight_summable hd y).mul_right (wrapBound f))).trans_eq ?_
  rw [tsum_mul_right, mul_assoc]
  rfl

private lemma periodVec_add_one (d : ℝ) (m : Fin 4 → ℤ) (μ : Fin 4) :
    periodVec d (m + Pi.single μ 1) = periodVec d m + d • EuclideanSpace.single μ 1 := by
  unfold periodVec
  rw [← smul_add]
  congr 1
  ext i
  by_cases hi : i = μ <;> simp [hi]

private lemma wrapShift (d : ℝ) (b : Bool) (y y' : Space) (μ : Fin 4) (f f' : Test)
    (h : ∀ z, f' (y' + (z + d • EuclideanSpace.single μ 1)) = f (y + z)) :
    wrapped d b f' y' = wrapped d (!b) f y := by
  let e := Equiv.addRight (Pi.single μ (1 : ℤ) : Fin 4 → ℤ)
  change (∑' m, wrapTerm d b y' f' m) = ∑' m, wrapTerm d (!b) y f m
  rw [← e.tsum_eq (wrapTerm d b y' f')]
  apply tsum_congr
  intro m
  change wrapTerm d b y' f' (m + Pi.single μ 1) = _
  simp only [wrapTerm, periodVec_add_one, h, Pi.add_apply, Finset.sum_add_distrib]
  have he : ∑ i, (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i = 1 := by
    simp [Pi.single_apply]
  rw [he]
  cases b <;> simp

/-- Translating by one period exchanges the two parity sums. -/
theorem wrappedSeam : WrappedSeam := by
  intro d b y μ f f' _ h
  apply wrapShift d b y y μ
  intro z
  rw [← add_assoc, h]

private lemma wrap_val_step {n : ℕ} [NeZero n] (u : ZMod n) :
    (u + 1).valMinAbs = u.valMinAbs + 1 - (if u = ((n / 2 : ℕ) : ZMod n) then (n : ℤ) else 0) := by
  have hn := NeZero.pos n
  have hr := u.valMinAbs_mem_Ioc
  have he : u = ((n / 2 : ℕ) : ZMod n) ↔ u.valMinAbs = ((n / 2 : ℕ) : ℤ) := by
    rw [ZMod.valMinAbs_spec, Int.cast_natCast, Set.mem_Ioc]
    exact (and_iff_left (by omega)).symm
  rw [ZMod.valMinAbs_spec, Set.mem_Ioc]
  rw [Set.mem_Ioc] at hr
  simp only [he]
  split_ifs <;> refine ⟨by simp, by omega⟩

open Classical in
private lemma wrap_position_step {N : ℕ+} (d : ℝ) (μ : Fin 4) (x : Lattice N) :
    position (d / N) (x + unitStep μ) =
      position (d / N) x + (d / N) • EuclideanSpace.single μ 1 - (if AtSeam μ x then d • EuclideanSpace.single μ 1 else 0) := by
  ext i
  by_cases hi : i = μ
  · subst i
    have hn : (N : ℝ) ≠ 0 := by positivity
    by_cases h : AtSeam μ x
    · rw [if_pos h]
      unfold AtSeam at h
      simp only [position, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, Pi.add_apply,
        unitStep, Pi.single_eq_same, PiLp.single_apply, if_true, wrap_val_step, if_pos h, smul_eq_mul]
      push_cast
      field_simp
    · rw [if_neg h, sub_zero]
      unfold AtSeam at h
      simp only [position, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, Pi.add_apply, unitStep, Pi.single_eq_same,
        PiLp.single_apply, if_true, wrap_val_step, if_neg h, smul_eq_mul]
      push_cast
      ring
  · split <;> simp [position, unitStep, hi]

/-- A lattice step exchanges the parity sums exactly when it crosses the seam. -/
theorem wrappedStep : WrappedStep := by
  intro N d b μ x f f' _ h
  rw [wrap_position_step]
  by_cases hx : AtSeam μ x
  · rw [if_pos hx, if_pos hx]
    apply wrapShift d b _ _ μ
    intro z
    rw [← h (position (d / N) x + z)]
    congr 1
    abel
  · rw [if_neg hx, if_neg hx, sub_zero]
    unfold wrapped
    apply tsum_congr
    intro m
    rw [add_right_comm (position (d / N) x), h]

private lemma wrap_position_bound {N : ℕ+} {d : ℝ} (hd : 0 < d) (x : Lattice N) (i : Fin 4) :
    |position (d / N) x i| ≤ d / 2 := by
  have hn : 0 < (N : ℝ) := by positivity
  have hi : |((x i).valMinAbs : ℝ)| * 2 ≤ (N : ℝ) := by
    have hr := (x i).valMinAbs_mem_Ioc
    rw [Set.mem_Ioc] at hr
    have ht : |(x i).valMinAbs| * 2 ≤ (N.val : ℤ) := by
      rw [abs_eq_max_neg]
      omega
    exact_mod_cast ht
  change |d / (N : ℝ) * ((x i).valMinAbs : ℝ)| ≤ _
  rw [abs_mul, abs_of_pos (div_pos hd hn)]
  calc
    _ ≤ d / (N : ℝ) * ((N : ℝ) / 2) := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).mpr hi) (by positivity)
    _ = d / 2 := by field_simp

private lemma wrap_far {N : ℕ+} {d : ℝ} (hd : 0 < d) (x : Lattice N) (f : Test)
    (hf : ∀ y ∈ tsupport f, ∀ i, |y i| < d / 2) (m : Fin 4 → ℤ) (hm : m ≠ 0) :
    f (position (d / N) x + periodVec d m) = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  change m i ≠ 0 at hi
  have hu : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast (show 1 ≤ |m i| by have := abs_pos.mpr hi; omega)
  let y := position (d / N) x
  have ht : |y i + d * (m i : ℝ)| < d / 2 := hf _ (subset_tsupport f h) i
  have hl : d ≤ |d * (m i : ℝ)| := by
    rw [abs_mul, abs_of_pos hd]
    exact le_mul_of_one_le_right hd.le hu
  have hr := abs_sub (y i + d * (m i : ℝ)) (y i)
  rw [add_sub_cancel_left] at hr
  have hy : |y i| ≤ d / 2 := wrap_position_bound hd x i
  linarith

/-- Inside the open box only the zero translate contributes. -/
theorem wrappedBox : WrappedBox := by
  intro N d x f hd hf
  have h (b : Bool) : wrapped d b f (position (d / N) x) = if true = b then f (position (d / N) x) else 0 := by
    unfold wrapped
    rw [tsum_eq_single (0 : Fin 4 → ℤ)]
    · have hz : (WithLp.toLp 2 fun _ : Fin 4 => (0 : ℝ) : Space) = 0 := rfl
      simp [hz]
    · intro m hm
      split
      · exact wrap_far hd x f hf m hm
      · rfl
  simp [h]

end
end TargetReconstruction
