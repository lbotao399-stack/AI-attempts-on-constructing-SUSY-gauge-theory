import GoT.Compat
import GoT.Lib.Band
import GoT.Lib.Move
import GoT.Stmt.LowEnergy
import GoT.Stmt.EnergyDense
import GoT.Stmt.TransferSupport

/-!
# Unit bands, plateau tests at every scale, and integrals over translated tests

`q n`, `d n`: projections onto energy at most `n` and onto unit bands, with decay in `n`.
`exists_plateau`, `scale_semi`: plateau tests with polynomial seminorms.
`smear_functional`: `∫ h(x) L(tr x g) dx = L(h ∗ g)`. From the proof of `PointField`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.Point

/-! ## Projections onto the bands and their differences -/

section Proj

open PoincareRep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

instance (E : ℝ) : CompleteSpace (U.low E) := (Band.isClosed_low U E).completeSpace_coe

omit [CompleteSpace H] in
theorem low_mono {E E' : ℝ} (h : E ≤ E') : U.low E ≤ U.low E' := fun _ hv f hf =>
  hv f (hf.mono_right fun _ hp => le_trans hp h)

variable (sp : U.SpectrumIn forwardCone)

/-- The spectral projection onto `[0, n]` on smooth vectors. -/
def q (n : ℕ) : Module.End ℂ U.smooth where
  toFun v := ⟨(U.low n).starProjection (v : H),
    Band.low_le_smooth U sp n (Submodule.starProjection_apply_mem _ _)⟩
  map_add' v w := Subtype.ext (by simp)
  map_smul' c v := Subtype.ext (by simp)

theorem q_mem (n : ℕ) (v : U.smooth) : (q U sp n v : H) ∈ U.low n :=
  Submodule.starProjection_apply_mem _ _

theorem q_perp (n : ℕ) (v : U.smooth) (w : H) (hw : w ∈ U.low n) :
    ⟪w, ((v - q U sp n v : U.smooth) : H)⟫_ℂ = 0 := by
  rw [← inner_conj_symm]
  have := Submodule.starProjection_inner_eq_zero (K := U.low n) (v : H) w hw
  change conj ⟪(v : H) - (U.low n).starProjection (v : H), w⟫_ℂ = 0
  rw [this, map_zero]

theorem q_unique (n : ℕ) (v u : U.smooth) (hu : (u : H) ∈ U.low n)
    (h : ∀ w ∈ U.low n, ⟪w, ((v - u : U.smooth) : H)⟫_ℂ = 0) : q U sp n v = u :=
  Subtype.ext (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu fun w hw => by
    have := h w hw
    rw [← inner_conj_symm]
    exact (congrArg conj this).trans (map_zero _))

theorem q_norm (n : ℕ) (v : U.smooth) : ‖(q U sp n v : H)‖ ≤ ‖(v : H)‖ :=
  Submodule.norm_starProjection_apply_le _ _

theorem q_move (n : ℕ) (x : E4) (v : U.smooth) : q U sp n (U.move x v) = U.move x (q U sp n v) := by
  refine q_unique U sp n _ _ (Band.trans_mem_low U (q_mem U sp n v) x) fun w hw => ?_
  have e : ((U.move x v - U.move x (q U sp n v) : U.smooth) : H) =
      U.trans x ((v - q U sp n v : U.smooth) : H) := (map_sub (U.trans x) _ _).symm
  rw [e, Move.inner_trans]
  exact q_perp U sp n v _ (Band.trans_mem_low U hw _)

variable (low : Stmt.LowEnergy) (den : Stmt.EnergyDense)

include low den in
theorem q_P (n : ℕ) (v : U.smooth) : q U sp n (U.P 0 v) = U.P 0 (q U sp n v) := by
  have L := (low H U sp n n.cast_nonneg).2.2.2 0
  refine q_unique U sp n _ _ (L _ (q_mem U sp n v)).1 fun w hw => ?_
  rw [← map_sub]
  let w' : U.smooth := ⟨w, Band.low_le_smooth U sp n hw⟩
  exact ((den H U sp).1 0 (v - q U sp n v) w').trans (q_perp U sp n v _ (L w' hw).1)

omit [CompleteSpace H] in
theorem energy_succ (k : ℕ) (v : U.smooth) :
    U.energy (k + 1) v = U.energy k v + U.P 0 (U.energy k v) := by
  simp only [energy, pow_succ', Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]

omit [CompleteSpace H] in
theorem energy_zero (v : U.smooth) : U.energy 0 v = v := by simp [energy]

include low den in
theorem q_energy (n k : ℕ) (v : U.smooth) : q U sp n (U.energy k v) = U.energy k (q U sp n v) := by
  induction k with
  | zero => simp only [energy_zero]
  | succ k ih => rw [energy_succ, energy_succ, map_add, q_P U sp low den, ih]

omit [CompleteSpace H] in
theorem gen_move (e x : E4) (v : U.smooth) : U.gen e (U.move x v) = U.move x (U.gen e v) := by
  refine Subtype.ext ?_
  have a : HasFDerivAt (fun y => U.trans y (v : H)) (fderiv ℝ (fun y => U.trans y (v : H)) 0) 0 :=
    ((ContDiff.differentiable (show ContDiff ℝ ∞ fun y => U.trans y (v : H) from v.2)
      (by simp)) 0).hasFDerivAt
  have b := ((U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp (0 : E4) a
  have c : (fun y => U.trans y (U.move x v : H)) = fun y => U.trans x (U.trans y (v : H)) :=
    funext fun y => by
      change U.trans y (U.trans x (v : H)) = _
      rw [← U.trans_add, add_comm, U.trans_add]
  change fderiv ℝ (fun y => U.trans y (U.move x v : H)) 0 e = _
  rw [c]
  exact congrArg (fun L : E4 →L[ℝ] H => L e) b.fderiv

omit [CompleteSpace H] in
theorem move_energy (k : ℕ) (x : E4) (v : U.smooth) :
    U.energy k (U.move x v) = U.move x (U.energy k v) := by
  have p (v : U.smooth) : U.P 0 (U.move x v) = U.move x (U.P 0 v) := by
    change (_ : ℂ) • U.gen _ (U.move x v) = _
    rw [gen_move]
    exact Subtype.ext (map_smul (U.trans x) _ _).symm
  induction k with
  | zero => simp only [energy_zero]
  | succ k ih =>
    rw [energy_succ, energy_succ, ih, p]
    exact Subtype.ext (map_add (U.trans x) _ _).symm

/-- The part of energy in `(n - 1, n]`. -/
def d : ℕ → Module.End ℂ U.smooth
  | 0 => q U sp 0
  | n + 1 => q U sp (n + 1) - q U sp n

theorem d_mem (n : ℕ) (v : U.smooth) : (d U sp n v : H) ∈ U.low n := by
  cases n with
  | zero => exact q_mem U sp 0 v
  | succ n =>
    exact Submodule.sub_mem _ (q_mem U sp (n + 1) v)
      (low_mono U (by push_cast; linarith) (q_mem U sp n v))

theorem d_sum (n : ℕ) (v : U.smooth) : ∑ i ∈ Finset.range (n + 1), d U sp i v = q U sp n v := by
  induction n with
  | zero => simp [d]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [d]

theorem d_move (n : ℕ) (x : E4) (v : U.smooth) : d U sp n (U.move x v) = U.move x (d U sp n v) := by
  cases n with
  | zero => exact q_move U sp 0 x v
  | succ n =>
    simp only [d, LinearMap.sub_apply, q_move]
    exact Subtype.ext (map_sub (U.trans x) _ _).symm

include low den in
theorem d_energy (n k : ℕ) (v : U.smooth) : d U sp n (U.energy k v) = U.energy k (d U sp n v) := by
  cases n with
  | zero => exact q_energy U sp low den 0 k v
  | succ n => simp only [d, LinearMap.sub_apply, q_energy U sp low den, map_sub]

theorem d_norm (n : ℕ) (v : U.smooth) : ‖(d U sp n v : H)‖ ≤ 2 * ‖(v : H)‖ := by
  cases n with
  | zero => exact (q_norm U sp 0 v).trans (by linarith [norm_nonneg (v : H)])
  | succ n =>
    refine (norm_sub_le _ _).trans ?_
    linarith [q_norm U sp (n + 1) v, q_norm U sp n v]

omit [CompleteSpace H] in
theorem gain {E : ℝ} (u : U.smooth)
    (h : E * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), (U.P 0 u : H)⟫_ℂ).re) :
    (1 + E) * ‖(u : H)‖ ≤ ‖((u + U.P 0 u : U.smooth) : H)‖ := by
  rcases eq_or_ne ‖(u : H)‖ 0 with z | z
  · rw [z, mul_zero]; exact norm_nonneg _
  have p : 0 < ‖(u : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
  have a : (⟪(u : H), ((u + U.P 0 u : U.smooth) : H)⟫_ℂ).re =
      ‖(u : H)‖ ^ 2 + (⟪(u : H), (U.P 0 u : H)⟫_ℂ).re := by
    rw [Submodule.coe_add, inner_add_right, add_re, inner_self_eq_norm_sq_to_K]
    norm_cast
  have b := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (u : H) ((u + U.P 0 u : U.smooth) : H))
  rw [a] at b
  refine le_of_mul_le_mul_left ?_ p
  nlinarith

include den in
theorem d_gain (n : ℕ) (v : U.smooth) : ((n : ℝ) + 1) * ‖(d U sp n v : H)‖ ≤
    2 * ‖((d U sp n v + U.P 0 (d U sp n v) : U.smooth) : H)‖ := by
  cases n with
  | zero =>
    have := gain U (E := 0) (d U sp 0 v) (by simpa using (den H U sp).2.1 (d U sp 0 v))
    have := norm_nonneg ((d U sp 0 v : U.smooth) : H)
    rw [Nat.cast_zero, zero_add, one_mul]
    rw [add_zero, one_mul] at *
    linarith
  | succ n =>
    have p : ∀ w ∈ U.low n, ⟪w, (d U sp (n + 1) v : H)⟫_ℂ = 0 := fun w hw => by
      have a := q_perp U sp n v w hw
      have b := q_perp U sp (n + 1) v w (low_mono U (by push_cast; linarith) hw)
      have e : (d U sp (n + 1) v : H) = ((v - q U sp n v : U.smooth) : H) -
          ((v - q U sp (n + 1) v : U.smooth) : H) := by
        simp [d]
      rw [e, inner_sub_right, a, b, sub_zero]
    have := gain U _ ((den H U sp).2.2.1 n n.cast_nonneg _ p)
    have := norm_nonneg ((d U sp (n + 1) v : U.smooth) : H)
    have : (0 : ℝ) ≤ n * ‖((d U sp (n + 1) v : U.smooth) : H)‖ := by positivity
    rw [Nat.cast_succ]
    generalize ‖((d U sp (n + 1) v + U.P 0 (d U sp (n + 1) v) : U.smooth) : H)‖ = A at *
    nlinarith

include low den in
/-- Energy powers control the parts of high energy. -/
theorem decay (n a b : ℕ) (v : U.smooth) : ((n : ℝ) + 1) ^ b * ‖(U.energy a (d U sp n v) : H)‖ ≤
    2 ^ (b + 1) * ‖(U.energy (a + b) v : H)‖ := by
  induction b with
  | zero =>
    rw [← d_energy U sp low den]
    simpa using d_norm U sp n (U.energy a v)
  | succ b ih =>
    have step (c : ℕ) : ((n : ℝ) + 1) * ‖(U.energy c (d U sp n v) : H)‖ ≤
        2 * ‖(U.energy (c + 1) (d U sp n v) : H)‖ := by
      have := d_gain U sp den n (U.energy c v)
      rwa [d_energy U sp low den, ← energy_succ] at this
    have all (b : ℕ) : ((n : ℝ) + 1) ^ b * ‖(U.energy a (d U sp n v) : H)‖ ≤
        2 ^ b * ‖(U.energy (a + b) (d U sp n v) : H)‖ := by
      induction b with
      | zero => simp
      | succ b ih =>
        calc _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ b * ‖(U.energy a (d U sp n v) : H)‖) := by ring
          _ ≤ ((n : ℝ) + 1) * (2 ^ b * ‖(U.energy (a + b) (d U sp n v) : H)‖) := by gcongr
          _ = 2 ^ b * (((n : ℝ) + 1) * ‖(U.energy (a + b) (d U sp n v) : H)‖) := by ring
          _ ≤ 2 ^ b * (2 * ‖(U.energy (a + b + 1) (d U sp n v) : H)‖) :=
            mul_le_mul_of_nonneg_left (step _) (by positivity)
          _ = _ := by rw [pow_succ]; ring_nf
    refine (all (b + 1)).trans ?_
    rw [← d_energy U sp low den, pow_succ _ (b + 1), mul_assoc]
    gcongr
    exact d_norm U sp n _

include den in
theorem q_tendsto (v : U.smooth) : Tendsto (fun n => (q U sp n v : H)) atTop (𝓝 (v : H)) := by
  rw [Metric.tendsto_atTop]
  intro s hs
  obtain ⟨E, -, w, hw, h⟩ := (den H U sp).2.2.2 v 0 (s / 2) (by positivity)
  rw [energy_zero, Submodule.coe_sub] at h
  obtain ⟨N, hN⟩ := exists_nat_ge E
  refine ⟨N, fun n hn => ?_⟩
  have e : q U sp n w = w := q_unique U sp n w w
    (low_mono U (hN.trans (Nat.cast_le.mpr hn)) hw) (by simp)
  have a := q_norm U sp n (v - w)
  rw [map_sub, e, Submodule.coe_sub, Submodule.coe_sub] at a
  rw [dist_eq_norm]
  calc ‖(q U sp n v : H) - v‖ = ‖((q U sp n v : H) - w) - ((v : H) - w)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ < s := by linarith

end Proj

/-! ## Translated tests -/

/-- Finite suprema of Schwartz seminorms. -/
abbrev sn (S : Finset (ℕ × ℕ)) (f : Test) : ℝ := S.sup (schwartzSeminormFamily ℂ E4 ℂ) f

/-- Translation of a test. -/
abbrev tr (a : E4) : Test →L[ℂ] Test := SchwartzMap.compSubConstCLM ℂ a

theorem iter_tr (n : ℕ) (f : Test) (y x : E4) :
    iteratedFDeriv ℝ n (tr y f) x = iteratedFDeriv ℝ n f (x - y) :=
  congrFun (iteratedFDeriv_comp_sub' (𝕜 := ℝ) (f := f) n y) x

theorem semi_tr (k n : ℕ) (g : Test) : ∃ C, 0 ≤ C ∧ ∀ y,
    SchwartzMap.seminorm ℂ k n (tr y g) ≤ C * (1 + ‖y‖) ^ k := by
  refine ⟨2 ^ (k - 1) * (SchwartzMap.seminorm ℂ k n g + SchwartzMap.seminorm ℂ 0 n g),
    by positivity, fun y => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  rw [iter_tr]
  have a : ‖x‖ ^ k ≤ 2 ^ (k - 1) * (‖x - y‖ ^ k + ‖y‖ ^ k) := by
    refine le_trans ?_ (add_pow_le (norm_nonneg _) (norm_nonneg _) k)
    gcongr
    simpa using norm_add_le (x - y) y
  have b := SchwartzMap.le_seminorm ℂ k n g (x - y)
  have c := SchwartzMap.le_seminorm ℂ 0 n g (x - y)
  rw [pow_zero, one_mul] at c
  have e1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg y])
  have e2 : ‖y‖ ^ k ≤ (1 + ‖y‖) ^ k := by gcongr; linarith
  calc _ ≤ 2 ^ (k - 1) * (‖x - y‖ ^ k + ‖y‖ ^ k) * ‖iteratedFDeriv ℝ n g (x - y)‖ := by gcongr
    _ = 2 ^ (k - 1) * (‖x - y‖ ^ k * ‖iteratedFDeriv ℝ n g (x - y)‖ +
        ‖y‖ ^ k * ‖iteratedFDeriv ℝ n g (x - y)‖) := by ring
    _ ≤ 2 ^ (k - 1) * (SchwartzMap.seminorm ℂ k n g * (1 + ‖y‖) ^ k +
        (1 + ‖y‖) ^ k * SchwartzMap.seminorm ℂ 0 n g) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact b.trans (le_mul_of_one_le_right (by positivity) e1)
      · exact mul_le_mul e2 c (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem semi_cont (k n : ℕ) (g : Test) : ∃ C, 0 ≤ C ∧ ∀ y, ‖y‖ ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr y g - g) ≤ C * ‖y‖ := by
  obtain ⟨C, C0, hC⟩ := semi_tr k (n + 1) g
  refine ⟨C * 2 ^ k, by positivity, fun y hy => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  have e : iteratedFDeriv ℝ n (tr y g - g : Test) x =
      iteratedFDeriv ℝ n g (x - y) - iteratedFDeriv ℝ n g x := by
    rw [← iter_tr]
    exact iteratedFDeriv_sub_apply ((tr y g).smooth n).contDiffAt (g.smooth n).contDiffAt
  have df (z : E4) : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) z :=
    (g.smooth (n + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n) z
  have b (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) g (x - t • y)‖ ≤ C * 2 ^ k := by
    rw [← iter_tr]
    refine (SchwartzMap.le_seminorm ℂ k (n + 1) _ x).trans ((hC _).trans ?_)
    have : ‖t • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_one₀ ht.2 (norm_nonneg _) hy
    gcongr
    linarith
  have m := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => (‖x‖ ^ k) • iteratedFDeriv ℝ n g (x - t • y))
    (f' := fun t : ℝ => (‖x‖ ^ k) • fderiv ℝ (iteratedFDeriv ℝ n g) (x - t • y) (-y))
    (C := C * 2 ^ k * ‖y‖)
    (fun t _ => by
      have a : HasDerivAt (fun r : ℝ => x - r • y) (-y) t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_sub x
      exact (((df _).hasFDerivAt.comp_hasDerivAt t a).const_smul (‖x‖ ^ k)).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_smul, norm_pow, norm_norm]
      calc _ ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ (n + 1) g (x - t • y)‖ * ‖y‖) := by
            gcongr
            rw [← norm_fderiv_iteratedFDeriv, ← norm_neg y]
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) g (x - t • y)‖ * ‖y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (b t ⟨ht.1, ht.2.le⟩) (norm_nonneg _))
  simp only [one_smul, zero_smul, sub_zero] at m
  rw [← smul_sub, norm_smul, norm_pow, norm_norm] at m
  rw [e]
  exact m

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem sn_growth (S : Finset (ℕ × ℕ)) (g : Test) : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ y,
    sn S (tr y g) ≤ C * (1 + ‖y‖) ^ M := by
  choose C C0 hC using fun i : ℕ × ℕ => semi_tr i.1 i.2 g
  have C0' := Finset.sum_nonneg fun i (_ : i ∈ S) => C0 i
  refine ⟨∑ i ∈ S, C i, S.sup Prod.fst, C0', fun y => ?_⟩
  refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => (hC i y).trans ?_
  have : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  gcongr
  · exact Finset.single_le_sum (fun i _ => C0 i) hi
  · exact this
  · exact Finset.le_sup (f := Prod.fst) hi

theorem sn_cont (S : Finset (ℕ × ℕ)) (g : Test) : ∃ C, 0 ≤ C ∧ ∀ y, ‖y‖ ≤ 1 →
    sn S (tr y g - g) ≤ C * ‖y‖ := by
  choose C C0 hC using fun i : ℕ × ℕ => semi_cont i.1 i.2 g
  have C0' := Finset.sum_nonneg fun i (_ : i ∈ S) => C0 i
  refine ⟨∑ i ∈ S, C i, C0', fun y hy => ?_⟩
  refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => (hC i y hy).trans ?_
  gcongr
  exact Finset.single_le_sum (fun i _ => C0 i) hi

theorem tr_tr (a b : E4) (g : Test) : tr a (tr b g) = tr (a + b) g := by
  ext x; simp only [SchwartzMap.compSubConstCLM_apply]; congr 1; abel

/-- Bounded linear maps are continuous along translations. -/
theorem cont_tr (J : Test →ₗ[ℂ] Y) (S : Finset (ℕ × ℕ)) (C : ℝ) (b : ∀ f, ‖J f‖ ≤ C * sn S f)
    (g : Test) : Continuous fun x => J (tr x g) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨D, D0, hD⟩ := sn_cont S (tr x g)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have t : Tendsto (fun y => |C| * (D * ‖y - x‖)) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y => |C| * (D * ‖y - x‖) := by fun_prop
    simpa using this.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  have hy : ‖y - x‖ ≤ 1 := by simpa [dist_eq_norm] using hy
  have e : J (tr y g) - J (tr x g) = J (tr (y - x) (tr x g) - tr x g) := by
    rw [tr_tr, sub_add_cancel, map_sub]
  rw [e]
  calc _ ≤ C * _ := b _
    _ ≤ |C| * _ := by gcongr; exact le_abs_self C
    _ ≤ _ := by gcongr; exact hD _ hy

theorem int_tr (J : Test →ₗ[ℂ] Y) (S : Finset (ℕ × ℕ)) (C : ℝ) (b : ∀ f, ‖J f‖ ≤ C * sn S f)
    (h g : Test) : Integrable fun x => h x • J (tr x g) := by
  obtain ⟨D, M, D0, hD⟩ := sn_growth S g
  have i : Integrable fun x : E4 => |C| * D * (2 ^ M * (‖h x‖ + ‖x‖ ^ M * ‖h x‖)) :=
    ((h.integrable.norm.add (h.integrable_pow_mul volume M)).const_mul _).const_mul _
  refine i.mono' (h.continuous.smul (cont_tr J S C b g)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  have p : (1 + ‖x‖) ^ M ≤ 2 ^ M * (1 + ‖x‖ ^ M) := by
    refine (add_pow_le zero_le_one (norm_nonneg x) M).trans ?_
    rw [one_pow]
    gcongr
    · norm_num
    · exact Nat.sub_le _ _
  calc _ ≤ ‖h x‖ * (|C| * (D * (2 ^ M * (1 + ‖x‖ ^ M)))) := by
        gcongr
        refine (b _).trans ?_
        gcongr
        · exact le_abs_self C
        · exact (hD x).trans (by gcongr)
    _ = _ := by ring

/-! ## A continuous functional commutes with a smearing over translations -/

open Band in
theorem ld_conv (e : E4) (h g : Test) : ∂_{e} (conv h g) = conv h (∂_{e} g) := by
  have g1 : (fun x : E4 => ⟪x, e⟫_ℝ).HasTemperateGrowth := by fun_prop
  have : 𝓕 (∂_{e} (conv h g)) = 𝓕 (conv h (∂_{e} g)) := by
    ext p
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    simp only [conv, SchwartzMap.fourier_convolution, GoT.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply g1, SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply', SchwartzMap.fourier_lineDerivOp_eq, smul_eq_mul, real_smul]
    ring
  exact (FourierTransform.fourierCLE ℂ Test).injective this

theorem ild_conv {n : ℕ} (m : Fin n → E4) (h g : Test) :
    ∂^{m} (Band.conv h g) = Band.conv h (∂^{m} g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LineDeriv.iteratedLineDerivOp_succ_left, ih, ld_conv,
      LineDeriv.iteratedLineDerivOp_succ_left]

theorem conv_apply (h g : Test) (z : E4) : Band.conv h g z = ∫ x, h x * g (z - x) := by
  simp [Band.conv, SchwartzMap.convolution_apply, convolution]

/-- Bounded continuous multilinear forms. -/
abbrev Cmp (n : ℕ) : Type :=
  BoundedContinuousFunction E4 (ContinuousMultilinearMap ℝ (fun _ : Fin n => E4) ℂ)

/-- The Banach space that carries finitely many Schwartz seminorms. -/
def Car (S : Finset (ℕ × ℕ)) : Type := ∀ i : S, Cmp i.1.2

instance (S : Finset (ℕ × ℕ)) : NormedAddCommGroup (Car S) :=
  inferInstanceAs (NormedAddCommGroup (∀ i : S, Cmp i.1.2))

instance (S : Finset (ℕ × ℕ)) : NormedSpace ℂ (Car S) :=
  haveI (n : ℕ) : NormedSpace ℂ (Cmp n) := BoundedContinuousFunction.instNormedSpace
  Pi.normedSpace

instance (S : Finset (ℕ × ℕ)) : CompleteSpace (Car S) :=
  inferInstanceAs (CompleteSpace (∀ i : S, Cmp i.1.2))

theorem car_bound (i : ℕ × ℕ) (f : Test) (x : E4) :
    ‖((‖x‖ ^ i.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.2 f x‖ ≤ SchwartzMap.seminorm ℂ i.1 i.2 f := by
  rw [norm_smul, norm_real, norm_pow, norm_norm]
  exact SchwartzMap.le_seminorm ℂ i.1 i.2 f x

def car (S : Finset (ℕ × ℕ)) : Test →ₗ[ℂ] Car S where
  toFun f i := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 f x)
    ((continuous_ofReal.comp (continuous_norm.pow _)).smul
      ((f.smooth i.1.2).continuous_iteratedFDeriv le_rfl)) _ (car_bound i.1 f)
  map_add' f g := by
    funext i; ext1 x
    change ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 (f + g : Test) x =
      ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 f x +
      ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 g x
    rw [← smul_add]
    congr 1
    exact iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt
  map_smul' c f := by
    funext i; ext1 x
    change ((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 (c • f : Test) x =
      c • (((‖x‖ ^ i.1.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.1.2 f x)
    rw [smul_comm c]
    congr 1
    exact iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt

theorem car_apply (S : Finset (ℕ × ℕ)) (f : Test) (i : S) (x : E4) (m : Fin i.1.2 → E4) :
    car S f i x m = ((‖x‖ ^ i.1.1 : ℝ) : ℂ) * ∂^{m} f x := by
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]; rfl

theorem car_le (S : Finset (ℕ × ℕ)) (f : Test) : ‖car S f‖ ≤ 1 * sn S f := by
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).mpr fun i => ?_
  refine (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).mpr fun x => ?_
  exact (car_bound i.1 f x).trans
    (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ E4 ℂ) (x := f) i.2)

theorem le_car (S : Finset (ℕ × ℕ)) (f : Test) : sn S f ≤ ‖car S f‖ := by
  refine Seminorm.finset_sup_apply_le (norm_nonneg _) fun i hi => ?_
  refine SchwartzMap.seminorm_le_bound ℂ i.1 i.2 _ (norm_nonneg _) fun x => ?_
  have a := norm_le_pi_norm (f := (car S f : ∀ i : S, Cmp i.1.2)) ⟨i, hi⟩
  have b := ((car S f) ⟨i, hi⟩).norm_coe_le_norm x
  refine le_trans (le_of_eq ?_) (b.trans a)
  change _ = ‖((‖x‖ ^ i.1 : ℝ) : ℂ) • iteratedFDeriv ℝ i.2 f x‖
  rw [norm_smul, norm_real, norm_pow, norm_norm]

/-- `∫ h(x) f(· - x) dx = h * f`, in the space of seminorms. -/
theorem car_conv (S : Finset (ℕ × ℕ)) (h g : Test) :
    ∫ x, h x • car S (tr x g) = car S (Band.conv h g) := by
  have I := int_tr (car S) S 1 (car_le S) h g
  funext i
  ext z m
  let ev : Car S →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun F => F i z m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (∏ j, ‖m j‖) fun F => by
        refine (ContinuousMultilinearMap.le_opNorm _ m).trans ?_
        rw [mul_comm]
        gcongr
        exact ((F i).norm_coe_le_norm z).trans (norm_le_pi_norm (f := (F : ∀ i : S, Cmp i.1.2)) i)
  have k := ev.integral_comp_comm I
  refine k.symm.trans ?_
  change ∫ x, h x • car S (tr x g) i z m = _
  simp only [car_apply]
  rw [ild_conv, conv_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have : ∂^{m} (tr x g) z = ∂^{m} g (z - x) := by
    rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, iter_tr,
      SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  simp only [this, smul_eq_mul]
  ring

/-- A functional with a Schwartz bound commutes with smearing over translations. -/
theorem smear_functional (L : Test →ₗ[ℂ] ℂ) (S : Finset (ℕ × ℕ)) (C : ℝ)
    (b : ∀ f, ‖L f‖ ≤ C * sn S f) (h g : Test) :
    ∫ x, h x * L (tr x g) = L (Band.conv h g) := by
  let S' := insert (0, 0) S
  have inj : Function.Injective (car S') := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    ext x
    have k : car S' f ⟨(0, 0), Finset.mem_insert_self _ _⟩ x 0 = 0 :=
      congrArg (fun F : Car S' => F ⟨(0, 0), Finset.mem_insert_self _ _⟩ x 0) hf
    simpa using (car_apply S' f ⟨(0, 0), Finset.mem_insert_self _ _⟩ x 0).symm.trans k
  let e := LinearEquiv.ofInjective (car S') inj
  have b' (f : Test) : ‖L f‖ ≤ |C| * ‖car S' f‖ := by
    refine (b f).trans ?_
    gcongr
    · exact le_abs_self C
    · refine le_trans ?_ (le_car S' f)
      exact Finset.sup_mono (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.subset_insert _ _) f
  let ℓ₀ : NormedSpace.Dual ℂ (LinearMap.range (car S')) :=
    (L ∘ₗ e.symm.toLinearMap).mkContinuous |C| fun y => by
      obtain ⟨f, rfl⟩ := e.surjective y
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact b' f
  obtain ⟨ℓ, hℓ, -⟩ := exists_extension_norm_eq _ ℓ₀
  have k (f : Test) : ℓ (car S' f) = L f := by
    have := hℓ (e f)
    refine Eq.trans this ?_
    simp [ℓ₀]
  rw [← k, ← car_conv, ← ℓ.integral_comp_comm (int_tr (car S') S' 1 (car_le S') h g)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_smul, k, smul_eq_mul]

/-! ## Plateau tests at all scales -/

/-- `x ↦ R⁴ k(R x)`. -/
def scale (R : ℝ) (hR : R ≠ 0) (k : Test) : Test :=
  ((R ^ 4 : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 R hR) : E4 ≃L[ℝ] E4) k

theorem scale_apply (R : ℝ) (hR : R ≠ 0) (k : Test) (x : E4) :
    scale R hR k x = ((R ^ 4 : ℝ) : ℂ) * k (R • x) := rfl

theorem scale_symbol (R : ℝ) (hR : 0 < R) (k : Test) (p : E4) :
    PoincareRep.symbol (scale R hR.ne' k) p = PoincareRep.symbol k (R⁻¹ • p) := by
  have c := Measure.integral_comp_smul (volume : Measure E4) (fun x : E4 => k x *
    cexp (I * ((x 0 * (R⁻¹ • p) 0 - ∑ j : Fin 3, x j.succ * (R⁻¹ • p) j.succ : ℝ) : ℂ))) R
  rw [PoincareRep.symbol, PoincareRep.symbol]
  have f : Module.finrank ℝ E4 = 4 := by simp
  rw [f, abs_of_pos (by positivity)] at c
  have e : ∀ x : E4, scale R hR.ne' k x *
      cexp (I * ((x 0 * p 0 - ∑ j : Fin 3, x j.succ * p j.succ : ℝ) : ℂ)) =
      ((R ^ 4 : ℝ) : ℂ) * (k (R • x) * cexp (I * (((R • x) 0 * (R⁻¹ • p) 0 -
        ∑ j : Fin 3, (R • x) j.succ * (R⁻¹ • p) j.succ : ℝ) : ℂ))) := fun x => by
    rw [scale_apply, mul_assoc]
    congr 5
    simp only [PiLp.smul_apply, smul_eq_mul]
    congr 1
    · field_simp <;> ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      field_simp <;> ring
  simp only [e]
  rw [integral_const_mul, c, ← Complex.coe_smul, smul_eq_mul, ← mul_assoc, ← ofReal_mul,
    mul_inv_cancel₀ (by positivity), ofReal_one, one_mul]

theorem scale_semi (a n : ℕ) (R : ℝ) (hR : 1 ≤ R) (k : Test) :
    SchwartzMap.seminorm ℂ a n (scale R (by positivity) k) ≤
      SchwartzMap.seminorm ℂ a n k * R ^ (4 + n) := by
  refine SchwartzMap.seminorm_le_bound ℂ a n _ (by positivity) fun x => ?_
  have R0 : 0 ≤ R := by linarith
  have e : iteratedFDeriv ℝ n (scale R (by positivity) k) x =
      ((R ^ 4 : ℝ) : ℂ) • R ^ n • iteratedFDeriv ℝ n k (R • x) := by
    have h1 := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := n) R (k.smooth n)) x
    rw [← h1]
    exact iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := ((R ^ 4 : ℝ) : ℂ)) (f := fun x => k (R • x))
      ((k.smooth n).comp (contDiff_const_smul R)).contDiffAt
  rw [e, norm_smul, norm_smul, norm_real, norm_pow, norm_pow, Real.norm_eq_abs, abs_of_nonneg R0]
  have s := SchwartzMap.le_seminorm ℂ a n k (R • x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg R0] at s
  have t : ‖x‖ ≤ R * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hR
  calc _ = ‖x‖ ^ a * ‖iteratedFDeriv ℝ n k (R • x)‖ * R ^ (4 + n) := by ring
    _ ≤ (R * ‖x‖) ^ a * ‖iteratedFDeriv ℝ n k (R • x)‖ * R ^ (4 + n) := by gcongr
    _ ≤ _ := by gcongr

/-- Tests with symbol one up to `4m` and seminorms of polynomial size. -/
theorem exists_plateau : ∃ k : ℕ → Test,
    (∀ m : ℕ, 1 ≤ m → ∀ p : E4, ‖p‖ ≤ 4 * m → PoincareRep.symbol (k m) p = 1) ∧
    ∀ S : Finset (ℕ × ℕ), ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → sn S (k m) ≤ C * (m : ℝ) ^ M := by
  obtain ⟨χ, -, -, h1, -⟩ := Band.exists_cutoff (isCompact_closedBall (0 : E4) 4)
    (isOpen_univ) (Set.subset_univ _)
  refine ⟨fun m => if h : (m : ℝ) ≠ 0 then scale m h (Band.ofSym χ) else 0, fun m hm p hp => ?_,
    fun S => ?_⟩
  · have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [dif_pos m0.ne']
    rw [scale_symbol _ m0, Band.symbol_ofSym]
    refine h1.self_of_nhdsSet _ ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos m0,
      inv_mul_le_iff₀ m0]
    linarith
  · have C0 : 0 ≤ ∑ i ∈ S, SchwartzMap.seminorm ℂ i.1 i.2 (Band.ofSym χ) :=
      Finset.sum_nonneg fun i _ => apply_nonneg (SchwartzMap.seminorm ℂ i.1 i.2) (Band.ofSym χ)
    refine ⟨_, 4 + S.sup Prod.snd, C0, fun m hm => ?_⟩
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have m0 : (m : ℝ) ≠ 0 := by positivity
    simp only [dif_pos m0]
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi =>
      (scale_semi i.1 i.2 m m1 _).trans ?_
    gcongr
    · exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 (Band.ofSym χ))
        (fun i _ => apply_nonneg _ _) hi
    · exact m1
    · exact Finset.le_sup (f := Prod.snd) hi

/-! ## The point field -/

section Main

variable {T : Theory} (h : Core T)

/-- The matrix element as a functional of the test. -/
def elt (V : T.L) (w v : T.U.smooth) : Test →ₗ[ℂ] ℂ where
  toFun f := ⟪(w : T.H), (T.field V f v : T.H)⟫_ℂ
  map_add' f g := by simp
  map_smul' c f := by simp

theorem elt_apply (V : T.L) (w v : T.U.smooth) (f : Test) :
    elt V w v f = ⟪(w : T.H), (T.field V f v : T.H)⟫_ℂ := rfl

include h in
theorem elt_move (V : T.L) (w v : T.U.smooth) (f : Test) (x : E4) :
    elt V (T.U.move (-x) w) (T.U.move (-x) v) f = elt V w v (tr x f) := by
  have e : T.U.move x (T.U.move (-x) v) = v := Subtype.ext (by
    change T.U.trans x (T.U.trans (-x) (v : T.H)) = v
    rw [← T.U.trans_add, add_neg_cancel, Move.trans_zero])
  have m := Move.move_field h V f x (T.U.move (-x) v)
  rw [e] at m
  rw [elt_apply, elt_apply, ← m]
  exact (Move.inner_trans T.U x _ _).symm

include h in
theorem elt_bound (V : T.L) : ∃ (N : ℕ) (C : ℝ) (S : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ w v f,
    ‖elt V w v f‖ ≤ C * ‖(w : T.H)‖ * ‖(T.U.energy N v : T.H)‖ * sn S f := by
  obtain ⟨N, hN⟩ := h.field_bound V
  obtain ⟨C, S, b⟩ := hN 0
  refine ⟨N, |C|, S, abs_nonneg _, fun w v f => ?_⟩
  have := b f v
  rw [energy_zero, zero_add] at this
  calc _ ≤ ‖(w : T.H)‖ * ‖(T.field V f v : T.H)‖ := norm_inner_le_norm _ _
    _ ≤ ‖(w : T.H)‖ * (|C| * sn S f * ‖(T.U.energy N v : T.H)‖) := by
      gcongr
      refine this.trans ?_
      gcongr
      exact le_abs_self C
    _ = _ := by ring

variable (low : Stmt.LowEnergy) (den : Stmt.EnergyDense) (sup : Stmt.TransferSupport)

/-- One term of the point field, `⟨w_i, φ_V(k_{i+j+1}) v_j⟩`. -/
def term (V : T.L) (k : ℕ → Test) (w v : T.U.smooth) (i : ℕ × ℕ) : ℂ :=
  elt V (d T.U h.spectrum i.1 w) (d T.U h.spectrum i.2 v) (k (i.1 + i.2 + 1))

/-- The summable weight. -/
def wt (i : ℕ × ℕ) : ℝ := 1 / ((i.1 : ℝ) + 1) ^ 2 * (1 / ((i.2 : ℝ) + 1) ^ 2)

theorem wt_nonneg (i : ℕ × ℕ) : 0 ≤ wt i := by unfold wt; positivity

theorem wt_summable : Summable wt := by
  have a : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  have n0 (n : ℕ) : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by positivity
  have := Summable.mul_of_nonneg a a n0 n0
  unfold wt; exact this

include low den in
theorem term_bound (V : T.L) (k : ℕ → Test) (hk : ∀ S : Finset (ℕ × ℕ), ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧
    ∀ m : ℕ, 1 ≤ m → sn S (k m) ≤ C * (m : ℝ) ^ M) : ∃ (N : ℕ) (C : ℝ), ∀ w v i,
    ‖term h V k w v i‖ ≤ C * ‖(T.U.energy N w : T.H)‖ * ‖(T.U.energy N v : T.H)‖ * wt i := by
  obtain ⟨N, C, S, C0, b⟩ := elt_bound h V
  obtain ⟨D, M, D0, hD⟩ := hk S
  refine ⟨N + (M + 2), C * D * 2 ^ (N + (M + 2) + 1) * 2 ^ (M + 2 + 1), fun w v i => ?_⟩
  obtain ⟨i, j⟩ := i
  have a1 := decay T.U h.spectrum low den i 0 (N + (M + 2)) w
  have a2 := decay T.U h.spectrum low den j N (M + 2) v
  rw [energy_zero, zero_add] at a1
  set W := ‖(d T.U h.spectrum i w : T.H)‖
  set X := ‖(T.U.energy N (d T.U h.spectrum j v) : T.H)‖
  set A := ‖(T.U.energy (N + (M + 2)) w : T.H)‖
  set B := ‖(T.U.energy (N + (M + 2)) v : T.H)‖
  have i1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [i.cast_nonneg (α := ℝ)]
  have j1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [j.cast_nonneg (α := ℝ)]
  have a1' : ((i : ℝ) + 1) ^ (M + 2) * W ≤ 2 ^ (N + (M + 2) + 1) * A := by
    refine le_trans ?_ a1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ i1 (Nat.le_add_left _ _)) (norm_nonneg _)
  have s : sn S (k (i + j + 1)) ≤ D * (((i : ℝ) + 1) ^ M * ((j : ℝ) + 1) ^ M) := by
    refine (hD _ (Nat.le_add_left _ _)).trans ?_
    rw [← mul_pow]
    gcongr
    push_cast
    nlinarith [i.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ),
      mul_nonneg (i.cast_nonneg (α := ℝ)) (j.cast_nonneg (α := ℝ))]
  have t : ‖term h V k w v (i, j)‖ ≤ C * W * X * (D * (((i : ℝ) + 1) ^ M * ((j : ℝ) + 1) ^ M)) :=
    (b _ _ _).trans (mul_le_mul_of_nonneg_left s (by positivity))
  refine t.trans ?_
  have m := mul_le_mul a1' a2 (by positivity) (by positivity)
  have e : C * W * X * (D * (((i : ℝ) + 1) ^ M * ((j : ℝ) + 1) ^ M)) =
      C * D * (((i : ℝ) + 1) ^ (M + 2) * W * (((j : ℝ) + 1) ^ (M + 2) * X)) * wt (i, j) := by
    simp only [wt, pow_add]
    field_simp <;> ring
  rw [e]
  calc _ ≤ C * D * (2 ^ (N + (M + 2) + 1) * A * (2 ^ (M + 2 + 1) * B)) * wt (i, j) := by
        have := wt_nonneg (i, j)
        gcongr
    _ = _ := by ring

theorem energy_move (N : ℕ) (x : E4) (v : T.U.smooth) :
    ‖(T.U.energy N (T.U.move x v) : T.H)‖ = ‖(T.U.energy N v : T.H)‖ := by
  rw [move_energy]
  exact LinearIsometryEquiv.norm_map _ _

theorem term_move (V : T.L) (k : ℕ → Test) (w v : T.U.smooth) (i : ℕ × ℕ) (x : E4) :
    term h V k (T.U.move (-x) w) (T.U.move (-x) v) i =
      elt V (d T.U h.spectrum i.1 w) (d T.U h.spectrum i.2 v) (tr x (k (i.1 + i.2 + 1))) := by
  rw [term, d_move, d_move, elt_move h]

include h in
theorem elt_sn (V : T.L) (w v : T.U.smooth) : ∃ (C : ℝ) (S : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ f,
    ‖elt V w v f‖ ≤ C * sn S f := by
  obtain ⟨N, C, S, C0, b⟩ := elt_bound h V
  exact ⟨_, S, by positivity, b w v⟩

include sup in
/-- Smearing a term over translations gives the field between two bands. -/
theorem term_int (V : T.L) (k : ℕ → Test)
    (hk : ∀ m : ℕ, 1 ≤ m → ∀ p : E4, ‖p‖ ≤ 4 * m → PoincareRep.symbol (k m) p = 1)
    (w v : T.U.smooth) (i : ℕ × ℕ) (f : Test) :
    ∫ x, f x * term h V k (T.U.move (-x) w) (T.U.move (-x) v) i =
      elt V (d T.U h.spectrum i.1 w) (d T.U h.spectrum i.2 v) f := by
  obtain ⟨C, S, -, b⟩ := elt_sn h V (d T.U h.spectrum i.1 w) (d T.U h.spectrum i.2 v)
  simp only [term_move]
  rw [smear_functional _ S C b, ← sub_eq_zero, ← map_sub]
  have m0 : (0 : ℝ) < ((i.1 + i.2 + 1 : ℕ) : ℝ) := by positivity
  refine sup T h V _ _ m0 (fun p hp => ?_) _ _ ?_ ?_
  · rw [Band.symbol_sub, Band.symbol_conv, hk _ (Nat.le_add_left _ _) p hp, mul_one, sub_self]
  · exact low_mono T.U (by exact_mod_cast (by omega : i.2 ≤ i.1 + i.2 + 1)) (d_mem _ _ _ _)
  · exact low_mono T.U (by exact_mod_cast (by omega : i.1 ≤ i.1 + i.2 + 1)) (d_mem _ _ _ _)

include low den in
theorem sum_bands (V : T.L) (w v : T.U.smooth) (f : Test) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      elt V (d T.U h.spectrum i.1 w) (d T.U h.spectrum i.2 v) f) atTop (𝓝 (elt V w v f)) := by
  have e (n : ℕ) : ∑ i ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      elt V (d T.U h.spectrum i.1 w) (d T.U h.spectrum i.2 v) f =
      ⟪(q T.U h.spectrum n w : T.H), (T.field V f (q T.U h.spectrum n v) : T.H)⟫_ℂ := by
    rw [Finset.sum_product, ← d_sum, ← d_sum, map_sum, Submodule.coe_sum, Submodule.coe_sum,
      sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]; rfl
  simp only [e]
  refine (q_tendsto T.U h.spectrum den w).inner ?_
  obtain ⟨N, hN⟩ := h.field_bound V
  obtain ⟨C, S, b⟩ := hN 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (tendsto_iff_norm_sub_tendsto_zero.mp
    (q_tendsto T.U h.spectrum den (T.U.energy N v))).const_mul (C * sn S f)
  rw [mul_zero] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
  have := b f (q T.U h.spectrum n v - v)
  rw [energy_zero, zero_add, map_sub, map_sub, ← q_energy T.U h.spectrum low den] at this
  exact this

end Main

end GoT.Point
