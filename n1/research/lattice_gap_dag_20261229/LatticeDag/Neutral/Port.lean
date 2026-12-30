import LatticeGap.Sectors
import GoT.Lib.Point
import GoT.Proof.LowEnergy
import GoT.Proof.SymbolBound
import GoT.Proof.EnergyDense
import GoT.Proof.TransferSupport
import WardLib.UnitaryMean

/-! The point field and averages over rotations for `Base T`. The proofs are those of the merged package
`gap_of_theory_20261227` (`GoT.Proof.TransferSupport`, `GoT.Proof.PointField`, `WardLib.UnitaryMean`), copied by `mkport.py` with
`SYM T` replaced by the clauses that they use. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv
open Complex Matrix Filter Topology MeasureTheory
open GoT LatticeGap

namespace LatticeDag.NeutralExp

/-- The clauses that are used: labels, rotations, fields, spectrum, injectivity. -/
structure Base (T : Theory) : Prop extends LabelSpaces T, LabelRotations T, Fields T where
  spectrum : T.U.SpectrumIn forwardCone
  field_injective : FieldInjective T

theorem move_field {T : Theory} (h : Base T) (V : T.L) (g : Test) (x : E4) (v : T.U.smooth) :
    T.U.move x (T.field V g v) = T.field V (g.compSubConstCLM ℂ x) (T.U.move x v) :=
  Subtype.ext (h.field_trans V x g _ (fun y => by simp) v)


namespace Tr
open GoT.TransferSupport GoT.Band GoT.PoincareRep

section Transfer

variable {T : Theory} (h : Base T)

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
  have m := move_field h V f x (T.U.move (-x) v)
  rw [e] at m
  rw [elt_apply, elt_apply, ← m]
  exact (Move.inner_trans T.U x _ _).symm

/-- The field on a fixed vector as a function of the test. -/
def vec (V : T.L) (v : T.U.smooth) : Test →ₗ[ℂ] T.H where
  toFun f := (T.field V f v : T.H)
  map_add' f g := by simp
  map_smul' c f := by simp

include h in
theorem vec_bound (V : T.L) (v : T.U.smooth) : ∃ (C : ℝ) (S : Finset (ℕ × ℕ)), ∀ f,
    ‖vec V v f‖ ≤ C * sn S f := by
  obtain ⟨N, hN⟩ := h.field_bound V
  obtain ⟨C, S, b⟩ := hN 0
  refine ⟨C * ‖(T.U.energy (0 + N) v : T.H)‖, S, fun f => ?_⟩
  have := b f v
  rw [show T.U.energy 0 = 1 from pow_zero _] at this
  exact this.trans (le_of_eq (by ring))

include h in
/-- `⟨w, φ_V(χ * f) v⟩ = ∫ χ(z) ⟨w, φ_V(f(· - z)) v⟩ dz`, for all smooth vectors. -/
theorem elt_conv (V : T.L) (w v : T.U.smooth) (χ f : Test) :
    ∫ z, χ z * elt V w v (tr z f) = elt V w v (conv χ f) := by
  obtain ⟨C, S, b⟩ := vec_bound h V v
  refine smear_functional _ S (‖(w : T.H)‖ * C) (fun f => ?_) χ f
  rw [mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (b f) (norm_nonneg _))

include h in
/-- Smears of the right vector. -/
theorem elt_right (V : T.L) (w v : T.U.smooth) (b f : Test) (hv : smear T.U b v = v) :
    elt V w v f = ∫ z, b (-z) * elt V w (T.U.move (-z) v) f := by
  have st (u : T.U.smooth) := h.field_star V f (TransferSupport.cj f) (TransferSupport.cj_apply f) u w
  rw [integral_neg_eq_self (fun z => b z * elt V w (T.U.move z v) f), elt_apply, st]
  conv_lhs => rw [← hv, smear_apply]
  rw [← integral_inner (T.U.smear_integrable b v)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [inner_smul_right, elt_apply, st]
  rfl

/-- Smears of the left vector. -/
theorem elt_left (V : T.L) (w v : T.U.smooth) (b f : Test) (hw : smear T.U b w = w) (z : E4) :
    elt V w v f = ∫ s, conj (b (s - z)) * elt V (T.U.move (s - z) w) v f := by
  rw [integral_sub_right_eq_self (fun s => conj (b s) * elt V (T.U.move s w) v f) z, elt_apply]
  conv_lhs => rw [← hw, smear_apply]
  rw [← inner_conj_symm, ← integral_inner (T.U.smear_integrable b w), ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [inner_smul_right, map_mul, inner_conj_symm]
  rfl

include h in
/-- The main formula: a matrix element between smeared vectors is an integral of matrix elements of
`φ_V(ker b s * f)`. -/
theorem elt_ker (V : T.L) (w v : T.U.smooth) (b f : Test) (hv : smear T.U b v = v)
    (hw : smear T.U b w = w) :
    elt V w v f = ∫ s, elt V (T.U.move s w) v (conv (ker b s) f) := by
  obtain ⟨C, S, bd⟩ := vec_bound h V v
  have mv (s z : E4) : T.U.move (s - z) w = T.U.move (-z) (T.U.move s w) := Subtype.ext (by
    change T.U.trans (s - z) (w : T.H) = T.U.trans (-z) (T.U.trans s (w : T.H))
    rw [← T.U.trans_add, neg_add_eq_sub])
  have e1 : elt V w v f = ∫ z, ∫ s, ker b s z * elt V (T.U.move s w) v (tr z f) := by
    rw [elt_right h V w v b f hv]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change b (-z) * _ = _
    rw [elt_left V w _ b f hw z, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change _ = ker b s z * _
    beta_reduce
    rw [ker_apply, mul_assoc, ← elt_move h, mv]
  have ct := cont_tr (vec V v) S C bd f
  have I : Integrable (Function.uncurry fun s z : E4 =>
      ker b s z * elt V (T.U.move s w) v (tr z f)) (volume.prod volume) := by
    have a := (int_tr (vec V v) S C bd (rf b) f).norm.convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) (b.integrable (μ := volume)).norm
    refine (a.mul_const ‖(w : T.H)‖).mono' ?_ (Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have c1 : Continuous fun x : E4 × E4 => ker b x.1 x.2 := by
        simp only [ker_apply]
        have := b.continuous
        exact (this.comp continuous_snd.neg).mul
          (Complex.continuous_conj.comp (this.comp (continuous_fst.sub continuous_snd)))
      exact c1.mul (((T.U.trans_continuous (w : T.H)).comp continuous_fst).inner
        (ct.comp continuous_snd))
    · obtain ⟨s, z⟩ := x
      change ‖ker b s z * ⟪T.U.trans s (w : T.H), vec V v (tr z f)⟫_ℂ‖ ≤
        ‖b (-z) • vec V v (tr z f)‖ * ‖b (s - z)‖ * ‖(w : T.H)‖
      have n := norm_inner_le_norm (𝕜 := ℂ) (T.U.trans s (w : T.H)) (vec V v (tr z f))
      rw [LinearIsometryEquiv.norm_map] at n
      rw [ker_apply, norm_mul, norm_mul, RCLike.norm_conj, norm_smul]
      calc _ ≤ ‖b (-z)‖ * ‖b (s - z)‖ * (‖(w : T.H)‖ * ‖vec V v (tr z f)‖) := by gcongr
        _ = _ := by ring
  rw [e1, ← integral_integral_swap I]
  exact integral_congr_ae (Eventually.of_forall fun s => elt_conv h V _ v (ker b s) f)

end Transfer

theorem support {T : Theory} (h : Base T) (V : T.L) (f : Test) (E : ℝ) (hE : 0 < E)
    (hf : ∀ p : E4, ‖p‖ ≤ 4 * E → PoincareRep.symbol f p = 0) (v w : T.U.smooth)
    (hv : (v : T.H) ∈ T.U.low E) (hw : (w : T.H) ∈ T.U.low E) : ⟪(w : T.H), (T.field V f v : T.H)⟫_ℂ = 0 := by
  obtain ⟨b, b1, bd⟩ := exists_band hE
  have fix (u : T.H) (hu : u ∈ T.U.low E) : smear T.U b u = u :=
    smear_low_eq_self T.U isClosed_forwardCone subset_rfl h.spectrum hu b b1
  have k := elt_ker h V w v b f (fix v hv) (fix w hw)
  have z (s : E4) : conv (ker b s) f = 0 := by
    refine symbol_inj (funext fun p => ?_)
    rw [symbol_conv]
    have z0 : PoincareRep.symbol (0 : Test) p = 0 := by simp [PoincareRep.symbol]
    rw [z0]
    by_cases hp : ‖p‖ ≤ 4 * E
    · rw [hf p hp, mul_zero]
    · rw [symbol_ker b s p fun q r hq hr e => hp (e ▸ (bd q r hq hr).le), zero_mul]
  simp only [z, map_zero, integral_zero] at k
  exact k

end Tr

namespace Pt
open GoT.Point GoT.Move GoT.PoincareRep

section Main

variable {T : Theory} (h : Base T)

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
  have m := move_field h V f x (T.U.move (-x) v)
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

variable (low : Stmt.LowEnergy) (den : Stmt.EnergyDense)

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
  refine Tr.support h V _ _ m0 (fun p hp => ?_) _ _ ?_ ?_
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

theorem pointField {T : Theory} (h : Base T) (V : T.L) : ∃ (N : ℕ) (C : ℝ)
    (Φ : T.U.smooth →ₗ⋆[ℂ] T.U.smooth →ₗ[ℂ] ℂ),
    (∀ w v, ‖Φ w v‖ ≤ C * ‖(T.U.energy N w : T.H)‖ * ‖(T.U.energy N v : T.H)‖) ∧
    ∀ w v, Continuous (fun x => Φ (T.U.move (-x) w) (T.U.move (-x) v)) ∧
      ∀ h : Test, ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ =
        ∫ x, h x * Φ (T.U.move (-x) w) (T.U.move (-x) v) := by
  have low : Stmt.LowEnergy := GoT.Proof.LowEnergy GoT.Proof.SymbolBound
  have den : Stmt.EnergyDense := GoT.Proof.EnergyDense GoT.Proof.SymbolBound
  obtain ⟨k, k1, k2⟩ := exists_plateau
  obtain ⟨N, C, b⟩ := term_bound h low den V k k2
  have sm (w v) : Summable (term h V k w v) :=
    Summable.of_norm_bounded _ (wt_summable.mul_left _) (b w v)
  let Φ : T.U.smooth →ₗ⋆[ℂ] T.U.smooth →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun w v => ∑' i, term h V k w v i)
      (fun w w' v => by
        rw [← (sm w v).tsum_add (sm w' v)]
        exact tsum_congr fun i => by simp [term, elt_apply])
      (fun c w v => by
        rw [smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun i => by simp [term, elt_apply, mul_comm])
      (fun w v v' => by
        rw [← (sm w v).tsum_add (sm w v')]
        exact tsum_congr fun i => by simp [term, elt_apply])
      (fun c w v => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun i => by simp [term, elt_apply])
  have hΦ (w v) : Φ w v = ∑' i, term h V k w v i := rfl
  have b' (w v) (x : E4) (i) : ‖term h V k (T.U.move (-x) w) (T.U.move (-x) v) i‖ ≤
      C * ‖(T.U.energy N w : T.H)‖ * ‖(T.U.energy N v : T.H)‖ * wt i := by
    have := b (T.U.move (-x) w) (T.U.move (-x) v) i
    rwa [energy_move, energy_move] at this
  have ct (w v) (i) : Continuous fun x => term h V k (T.U.move (-x) w) (T.U.move (-x) v) i := by
    obtain ⟨D, S, -, e⟩ := elt_sn h V (d T.U h.spectrum i.1 w) (d T.U h.spectrum i.2 v)
    simp only [term_move]
    exact cont_tr _ S D e _
  refine ⟨N, C * ∑' i, wt i, Φ, fun w v => ?_, fun w v => ⟨?_, fun f => ?_⟩⟩
  · rw [hΦ]
    refine (tsum_of_norm_bounded (wt_summable.hasSum.mul_left _) (b w v)).trans (le_of_eq ?_)
    ring
  · simp only [hΦ]
    exact continuous_tsum (ct w v) (wt_summable.mul_left _) fun i x => b' w v x i
  · simp only [hΦ]
    set K := C * ‖(T.U.energy N w : T.H)‖ * ‖(T.U.energy N v : T.H)‖ with hK
    have s := hasSum_integral_of_dominated_convergence (μ := volume)
      (F := fun i x => f x * term h V k (T.U.move (-x) w) (T.U.move (-x) v) i)
      (f := fun x => f x * ∑' i, term h V k (T.U.move (-x) w) (T.U.move (-x) v) i)
      (fun i x => ‖f x‖ * (K * wt i))
      (fun i => (f.continuous.mul (ct w v i)).aestronglyMeasurable)
      (fun i => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (b' w v x i) (norm_nonneg _))
      (Eventually.of_forall fun x => (wt_summable.mul_left _).mul_left _)
      (by
        simp only [tsum_mul_left]
        exact f.integrable.norm.mul_const _)
      (Eventually.of_forall fun x => (sm _ _).hasSum.mul_left _)
    simp only [term_int h V k k1] at s
    have r : Tendsto (fun n : ℕ => Finset.range (n + 1) ×ˢ Finset.range (n + 1)) atTop atTop := by
      refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) fun x => ⟨x.1 + x.2, ?_⟩
      · exact Finset.product_subset_product (Finset.range_mono (by omega))
          (Finset.range_mono (by omega))
      · simp only [Finset.mem_product, Finset.mem_range]; omega
    exact tendsto_nhds_unique (sum_bands h low den V w v f) (s.comp r)

end Pt

namespace Avg
open GoT.WardLib GoT.WardLib.UnitaryMean
variable {T : Theory}

theorem coords (h : Base T) (n : ℕ) : ∃ (d : ℕ) (b : Fin d → T.L) (c : Fin d → T.L →ₗ[ℂ] ℂ), (∀ i, b i ∈ T.dim n) ∧
    ∀ V ∈ T.dim n, V = ∑ i, c i V • b i := by
  haveI := h.dim_finite n
  let b := Module.finBasis ℂ (T.dim n)
  choose c hc using fun i => LinearMap.exists_extend (b.coord i)
  refine ⟨_, fun i => (b i : T.L), c, fun i => (b i).2, fun V hV => ?_⟩
  have hc' (i) : c i V = b.repr ⟨V, hV⟩ i := by
    rw [← Basis.coord_apply, ← hc i]; rfl
  have k := congrArg (fun x : T.dim n => (x : T.L)) (b.sum_repr ⟨V, hV⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at k
  simp only [hc']; exact k.symm

theorem average (h : Base T) (F : T.L → SL2 × SL2 → T.L) (add : ∀ V W g, F (V + W) g = F V g + F W g)
    (smul : ∀ (c : ℂ) V g, F (c • V) g = c • F V g) (mem : ∀ V, ∃ n, ∀ g, F V g ∈ T.dim n)
    (pol : ∀ V (ℓ : T.L →ₗ[ℂ] ℂ), Pol fun g => ℓ (F V g)) :
    ∃ p : Module.End ℂ T.L, (∀ V (ℓ : T.L →ₗ[ℂ] ℂ), ℓ (p V) = m fun g => ℓ (F V g)) ∧
      ∀ V n, (∀ g, F V g ∈ T.dim n) → p V ∈ T.dim n := by
  have ex (V n) (hV : ∀ g, F V g ∈ T.dim n) : ∃ W ∈ T.dim n, ∀ ℓ : T.L →ₗ[ℂ] ℂ, ℓ W = m fun g => ℓ (F V g) := by
    obtain ⟨d, b, c, hb, hc⟩ := coords h n
    refine ⟨∑ i, m (fun g => c i (F V g)) • b i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i), fun ℓ => ?_⟩
    have e (g) : ℓ (F V g) = ∑ i, c i (F V g) * ℓ (b i) := by
      conv_lhs => rw [hc _ (hV g)]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp only [e, m_sum _ fun i => pol V (c i), map_sum, map_smul, smul_eq_mul]
  choose p hp using fun V => (mem V).elim fun n hn => (ex V n hn).imp fun W hW => hW.2
  have uni {V W} (e : ∀ ℓ : T.L →ₗ[ℂ] ℂ, ℓ W = m fun g => ℓ (F V g)) : p V = W :=
    dual_ext fun ℓ => (hp V ℓ).trans (e ℓ).symm
  refine ⟨{ toFun := p, map_add' := fun V W => uni fun ℓ => ?_, map_smul' := fun c V => uni fun ℓ => ?_ }, hp, fun V n hV => ?_⟩
  · simp only [add, map_add, m_add (pol V ℓ) (pol W ℓ), hp]
  · simp only [smul, map_smul, smul_eq_mul, m_mul, hp, RingHom.id_apply]
  · obtain ⟨W, hW, e⟩ := ex V n hV
    change p V ∈ T.dim n
    rw [uni e]; exact hW

theorem rot_pol (h : Base T) (V) (ℓ : T.L →ₗ[ℂ] ℂ) : Pol fun g => ℓ (T.rot g V) := by
  obtain ⟨p, hp⟩ := h.rot_poly V ℓ
  exact ⟨p, fun g => hp g.1 g.2⟩

end Avg

end LatticeDag.NeutralExp
