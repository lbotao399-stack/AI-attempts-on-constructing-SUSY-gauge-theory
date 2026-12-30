import LatticeGap.Root
import LatticeGap.Wedge

/-!
# "Not a generalized free theory", for one pure vacuum

`Nonfree T` says that `T` is in none of three classes: `GaussFour`, `MajoranaPair`, `Canonical`.
`FinalNonfree` is `Final` with this clause for almost every vacuum, `Programme.NonfreeSectors` is
its node, and `finalNonfree_of_nodes` checks that the nodes give it. Nothing is proved here about
the lattice. What the three classes do not contain is listed in `NOTES.md` §6.

1. `Wedge.lean`: algebra of the witness of #1525: `w(∧²S) = 0`, and the values `-135/8`, `-57375/512`.
2. The classes and the clause.
3. The short-distance behaviour `LogRunning` excludes `MajoranaPair` and `Canonical`.
4. The stronger target and its node.
-/

noncomputable section

open scoped InnerProductSpace Topology BigOperators
open MeasureTheory Filter Complex GoT GoT.Theory Matrix

namespace LatticeGap

/-! ## 2. Connected two-point functions and the excluded classes

Everything is said about `T.dim 6`. In a lattice limit this space is the span of the six gauge
invariant gluino bilinears `λ^a_i λ^a_j` (`IsLatticeLimit.dim`), so no label, basis, phase or
normalization is chosen here.

The clause is meant only for such theories, where `T.dim 6` has even fields of dimension exactly three, and with
`‖Ω‖ = 1`. `T.dim 6` is the space of dimension **at most** three. `GaussFour` has no signs for odd fields, so a
Gaussian theory with an odd field in `T.dim 6` is not in class 1. In `FinalNonfree` both conditions hold, by
`IsLatticeLimit.dim` and `Good`. -/

variable (T : Theory)

/-- The vacuum expectation value of an operator. -/
def mean (A : Module.End ℂ T.U.smooth) : ℂ := ⟪(T.Ω : T.H), (A T.Ω : T.H)⟫_ℂ

/-- The field minus its vacuum expectation value. -/
def centred (V : T.L) (h : Test) : Module.End ℂ T.U.smooth :=
  T.field V h - mean T (T.field V h) • 1

/-- `F` is holomorphic in the tube of two points, and its boundary value is the connected two-point
function `⟨φ_V(x) φ_V'(y)⟩ - ⟨φ_V(x)⟩⟨φ_V'(y)⟩` at real times. Its values at `euclid` are the
Euclidean two-point function. -/
def Connected (V V' : T.L) (F : (Fin 2 → Fin 4 → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ F (tube 2) ∧ ∀ h : Fin 2 → Test, (∀ j, HasCompactSupport (h j)) →
    Tendsto (fun ε : ℝ => ∫ x : Fin 2 → E4,
        F (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) * ∏ j, h j (x j))
      (𝓝[>] 0)
      (𝓝 (mean T (T.field V (h 0) * T.field V' (h 1)) -
        mean T (T.field V (h 0)) * mean T (T.field V' (h 1))))

/-- **Class 1.** The fields of dimension three are jointly Gaussian up to fourth order: the
connected four-point functions are zero. -/
def GaussFour : Prop :=
  ∀ V : Fin 4 → T.L, (∀ j, V j ∈ T.dim 6) → ∀ h : Fin 4 → Test, (∀ j, HasCompactSupport (h j)) →
    let A j := centred T (V j) (h j)
    mean T (A 0 * A 1 * A 2 * A 3) = mean T (A 0 * A 1) * mean T (A 2 * A 3) +
      mean T (A 0 * A 2) * mean T (A 1 * A 3) + mean T (A 0 * A 3) * mean T (A 1 * A 2)

/-- **Class 2.** The fields of dimension three have the connected two-point functions of the
bilinears `λ^a_i λ^a_j` of one Gaussian Majorana field in the adjoint representation, plus numbers.
The covariance `δ^{ab} S(x,y)` is arbitrary: any mass spectrum, no symmetry. The matrix `z x`, which
expresses the fields by the six bilinears, is arbitrary at each point. -/
def MajoranaPair : Prop :=
  ∃ (z : E4 → T.L → Fin 6 → ℂ) (S : E4 → E4 → Matrix (Fin 4) (Fin 4) ℂ),
    ∀ V ∈ T.dim 6, ∀ V' ∈ T.dim 6, ∀ F, Connected T V V' F → ∀ x y : E4, x 0 < y 0 →
      F (euclid ![x, y]) = -3 * ∑ p, ∑ q, z x V p * wedge (S x y) p q * z y V' q

/-- Zero near `t = 0`, or asymptotic to `c t^a (log t)^i` with an integer `a` and a natural
number `i`. -/
def PowerLog (f : ℝ → ℂ) : Prop :=
  (∀ᶠ t in 𝓝[>] 0, f t = 0) ∨ ∃ (c : ℂ) (a : ℤ) (i : ℕ), c ≠ 0 ∧
    Tendsto (fun t : ℝ => f t / ((t : ℂ) ^ a * (Real.log t : ℂ) ^ i)) (𝓝[>] 0) (𝓝 c)

/-- The point at Euclidean time `t` over the origin. -/
def timePoint (t : ℝ) : E4 := EuclideanSpace.single 0 t

/-- **Class 3.** At short distance the two-point functions of the fields of dimension three are
powers times nonnegative powers of the logarithm. So are those of all Wick polynomials, with
derivatives, in finitely many free fields of any spins and any masses `≥ 0`. -/
def Canonical : Prop :=
  ∀ V ∈ T.dim 6, ∀ V' ∈ T.dim 6, ∀ F, Connected T V V' F →
    PowerLog fun t => F (euclid ![0, timePoint t])

/-- **The clause.** The theory is in none of the three classes of free theories. -/
structure Nonfree : Prop where
  four : ¬ GaussFour T
  pair : ¬ MajoranaPair T
  log : ¬ Canonical T

variable {T}

/-- Wick's rule for three colours gives `-3 ∧²S`: this is where class 2 comes from. -/
theorem wick_colours (S : Matrix (Fin 4) (Fin 4) ℂ) (p q : Fin 6) :
    let C : Fin 3 → Fin 4 → Fin 3 → Fin 4 → ℂ := fun a i b j => if a = b then S i j else 0
    ∑ a, ∑ b, (C a (spinPair p).1 b (spinPair q).2 * C a (spinPair p).2 b (spinPair q).1 -
      C a (spinPair p).1 b (spinPair q).1 * C a (spinPair p).2 b (spinPair q).2) =
      -3 * wedge S p q := by
  simp only [Fin.sum_univ_three, wedge]
  simp
  ring

/-- A test of the definition: if all fields of dimension three are numbers, the clause fails. -/
theorem not_nonfree_of_numbers (h1 : ‖(T.Ω : T.H)‖ = 1)
    (h : ∀ V ∈ T.dim 6, ∀ g, ∃ c : ℂ, T.field V g = c • 1) : ¬ Nonfree T := by
  refine fun n => n.four fun V hV g _ => ?_
  have z : ∀ j, centred T (V j) (g j) = 0 := by
    intro j
    obtain ⟨c, hc⟩ := h _ (hV j) (g j)
    have m : mean T (c • 1) = c := by
      simp [mean, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
    rw [centred, hc, m, sub_self]
  simp [z, mean]

theorem integrable_smear {F : (Fin 2 → Fin 4 → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (tube 2))
    (h : Fin 2 → Test) (hh : ∀ j, HasCompactSupport (h j)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : Fin 2 → E4 =>
      F (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) * ∏ j, h j (x j)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · refine Continuous.mul ?_ (continuous_finset_prod _ fun j _ =>
      (h j).continuous.comp (continuous_apply j))
    refine hF.continuousOn.comp_continuous (by fun_prop) fun x => ?_
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    simp [hε]
  · refine HasCompactSupport.mul_left ?_
    have K : IsCompact (Set.univ.pi fun j => tsupport (h j)) := isCompact_univ_pi hh
    refine HasCompactSupport.of_support_subset_isCompact K fun x hx j _ => ?_
    exact subset_tsupport _ fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)

/-- The connected function is the function `W` of `Continues` (so of `Vacua.W`) minus the product
of the one-point functions. -/
theorem Continues.connected {V V' : T.L} {F : (Fin 2 → Fin 4 → ℂ) → ℂ}
    (hF : Continues T ![V, V'] F) {m m' : ℂ} (hm : ∀ h, mean T (T.field V h) = m * ∫ x, h x)
    (hm' : ∀ h, mean T (T.field V' h) = m' * ∫ x, h x) :
    Connected T V V' fun z => F z - m * m' := by
  refine ⟨hF.1.sub_const _, fun h hh => ?_⟩
  have e : ∫ x : Fin 2 → E4, ∏ j, h j (x j) = (∫ x, h 0 x) * ∫ x, h 1 x := by
    rw [integral_fintype_prod_eq_prod (ι := Fin 2) (𝕜 := ℂ) (E := fun _ => E4) (fun j x => h j x), Fin.prod_univ_two]
  have l := (hF.2 h hh).sub (tendsto_const_nhds (x := m * m' * ((∫ x, h 0 x) * ∫ x, h 1 x)))
  have r : ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (![V, V'] j) (h j)).prod T.Ω : T.H)⟫_ℂ -
      m * m' * ((∫ x, h 0 x) * ∫ x, h 1 x) = mean T (T.field V (h 0) * T.field V' (h 1)) -
        mean T (T.field V (h 0)) * mean T (T.field V' (h 1)) := by
    rw [hm, hm']
    simp only [mean, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    simp
    ring
  rw [r] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have i1 := integrable_smear hF.1 h hh hε
  have i2 := integrable_smear (F := fun _ => m * m') (differentiableOn_const _) h hh hε
  rw [← e, ← integral_const_mul, ← integral_sub i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-! ## 3. Short-distance behaviour which excludes classes 2 and 3 -/

/-- The mass bilinears get the factor `log (1/r)`, the axial ones the factor one. -/
def logFactor (r : ℝ) : Matrix (Fin 6) (Fin 6) ℂ := twoFour (Real.log (1 / r) : ℂ)

/-- **The short-distance witness**, as the notes have it. `V` are six fields of dimension three and
`F` their connected two-point functions. `d⁶ D_d ⟨V V⟩ D_d` has one invertible limit `M` along two
sequences of distances `r` and `s`, and `log (1/s)` is about twice `log (1/r)`. The four pairs of
points on the time axis are cyclic: `x₁ = 0`, `x₂ = r`, `y₁ = 2r`, `y₂ = r + s`.
[OA Sector Wick, (5) and Lemma 2 (7), with `r = a_q`, `s = a_{2q}`; the note has the distances `r`
and `s`, here also `2r` and `r + s`] -/
structure LogRunning (T : Theory) : Prop where
  out : ∃ (V : Fin 6 → T.L) (F : Fin 6 → Fin 6 → (Fin 2 → Fin 4 → ℂ) → ℂ) (r s : ℕ → ℝ)
    (M : Matrix (Fin 6) (Fin 6) ℂ),
    (∀ p, V p ∈ T.dim 6) ∧ (∀ p q, Connected T (V p) (V q) (F p q)) ∧
    (∀ n, 0 < r n ∧ r n < 1) ∧ (∀ n, 0 < s n ∧ s n < 1) ∧ Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun n => Real.log (1 / r n) / Real.log (1 / s n)) atTop (𝓝 (1 / 2)) ∧
    M.det ≠ 0 ∧ (∀ b, twoFour b * M = M * twoFour b) ∧
    (let G := fun x y => Matrix.of fun p q => F p q (euclid ![timePoint x, timePoint y])
     let N := fun d x y : ℝ => (d : ℂ) ^ 6 • (logFactor d * G x y * logFactor d)
     Tendsto (fun n => N (r n) 0 (2 * r n)) atTop (𝓝 ((1 / 64 : ℂ) • M)) ∧
     Tendsto (fun n => N (r n) (r n) (2 * r n)) atTop (𝓝 M) ∧
     Tendsto (fun n => N (r n) 0 (r n + s n)) atTop (𝓝 M) ∧
     Tendsto (fun n => N (s n) (r n) (r n + s n)) atTop (𝓝 M))

theorem tendsto_det_matrix {ι : Type*} {l : Filter ι} {A : ι → Matrix (Fin 6) (Fin 6) ℂ}
    {B : Matrix (Fin 6) (Fin 6) ℂ} (h : Tendsto A l (𝓝 B)) :
    Tendsto (fun n => (A n).det) l (𝓝 B.det) := by
  have c : Continuous fun A : Matrix (Fin 6) (Fin 6) ℂ => A.det := Continuous.matrix_det continuous_id
  exact (c.tendsto B).comp h

theorem tendsto_inv_matrix {ι : Type*} {l : Filter ι} {A : ι → Matrix (Fin 6) (Fin 6) ℂ}
    {B : Matrix (Fin 6) (Fin 6) ℂ} (h : Tendsto A l (𝓝 B)) (hB : B.det ≠ 0) :
    Tendsto (fun n => (A n)⁻¹) l (𝓝 B⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have c : Continuous fun A : Matrix (Fin 6) (Fin 6) ℂ => A.adjugate :=
    Continuous.matrix_adjugate continuous_id
  exact ((tendsto_det_matrix h).inv₀ hB).smul ((c.tendsto B).comp h)

theorem tendsto_wickDefect {ι : Type*} {l : Filter ι} {A : ι → Matrix (Fin 6) (Fin 6) ℂ}
    {B : Matrix (Fin 6) (Fin 6) ℂ} (h : Tendsto A l (𝓝 B)) (hB : B.det ≠ 0) :
    Tendsto (fun n => wickDefect (A n)) l (𝓝 (wickDefect B)) := by
  have t : ∀ {A : ι → Matrix (Fin 6) (Fin 6) ℂ} {B}, Tendsto A l (𝓝 B) →
      Tendsto (fun n => (A n).trace) l (𝓝 B.trace) := fun h =>
    ((continuous_id.matrix_trace).tendsto _).comp h
  exact ((t h).pow 3).sub ((tendsto_det_matrix h).mul ((t (tendsto_inv_matrix h hB)).pow 3))

theorem wedge_smul (s : ℂ) (S : Matrix (Fin 4) (Fin 4) ℂ) : wedge (s • S) = s ^ 2 • wedge S := by
  ext p q
  simp only [wedge, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The witness excludes class 2, by the value `-135/8`. -/
theorem LogRunning.not_majoranaPair (h : LogRunning T) : ¬ MajoranaPair T := by
  rintro ⟨z, S, hz⟩
  obtain ⟨V, F, r, s, M, hV, hF, hr, hs, -, hrs, hM, hc, h₁₁, h₂₁, h₁₂, h₂₃⟩ := h.out
  set D := fun n => logFactor (r n) with hD
  set G := fun s t => Matrix.of fun p q => F p q (euclid ![timePoint s, timePoint t]) with hG
  have h₂₂ : Tendsto (fun n => (s n : ℂ) ^ 6 • (D n * G (r n) (r n + s n) * D n)) atTop
      (𝓝 (twoFour (1 / 2) * M * twoFour (1 / 2))) := by
    have c : Continuous twoFour := by
      refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    have l : Tendsto (fun n => twoFour ((Real.log (1 / r n) / Real.log (1 / s n) : ℝ) : ℂ)) atTop
        (𝓝 (twoFour (1 / 2))) := by
      have := (c.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp hrs)
      simpa [Function.comp_def] using this
    refine ((l.mul h₂₃).mul l).congr fun n => ?_
    have p : (Real.log (1 / s n) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hs n).1).mpr (hs n).2)).ne'
    have e₁ : twoFour ((Real.log (1 / r n) / Real.log (1 / s n) : ℝ) : ℂ) * logFactor (s n) = D n := by
      rw [hD, logFactor, twoFour_mul, Complex.ofReal_div, div_mul_cancel₀ _ p]; rfl
    have e₂ : logFactor (s n) * twoFour ((Real.log (1 / r n) / Real.log (1 / s n) : ℝ) : ℂ) = D n := by
      rw [hD, logFactor, twoFour_mul, Complex.ofReal_div, mul_div_cancel₀ _ p]; rfl
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc _ = (twoFour ((Real.log (1 / r n) / Real.log (1 / s n) : ℝ) : ℂ) * logFactor (s n)) *
          G (r n) (r n + s n) *
          (logFactor (s n) * twoFour ((Real.log (1 / r n) / Real.log (1 / s n) : ℝ) : ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e₁, e₂]
  let Z : ℝ → Matrix (Fin 6) (Fin 6) ℂ := fun s => Matrix.of fun p q => z (timePoint s) (V p) q
  let X : ℕ → ℝ → Matrix (Fin 6) (Fin 6) ℂ := fun n s => D n * Z s
  have key : ∀ (n : ℕ) (s t : ℝ) (c : ℂ), s < t → c ^ 2 • (D n * G s t * D n) =
      (-3 : ℂ) • (X n s * wedge (c • S (timePoint s) (timePoint t)) * (X n t)ᵀ) := by
    intro n s t c hst
    have g : G s t = (-3 : ℂ) • (Z s * wedge (S (timePoint s) (timePoint t)) * (Z t)ᵀ) := by
      ext p q
      simp only [hG, Matrix.of_apply]
      rw [hz _ (hV p) _ (hV q) _ (hF p q) _ _ (by simpa [timePoint] using hst)]
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Matrix.transpose_apply, Z,
        Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have d : (D n)ᵀ = D n := by simp [hD, logFactor, twoFour, diagonal_transpose]
    rw [g, wedge_smul, Matrix.transpose_mul, d]
    simp only [X, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul]
    rw [mul_comm]
  have hh : (twoFour (1 / 2)).det ≠ 0 := by rw [twoFour_det]; norm_num
  have d₁₁ : ((1 / 64 : ℂ) • M).det ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (by norm_num) hM
  have d₂₂ : (twoFour (1 / 2) * M * twoFour (1 / 2)).det ≠ 0 := by
    rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero hh hM) hh
  have lim := ((h₁₁.mul (tendsto_inv_matrix h₂₁ hM)).mul h₂₂).mul (tendsto_inv_matrix h₁₂ hM)
  have val : (1 / 64 : ℂ) • M * M⁻¹ * (twoFour (1 / 2) * M * twoFour (1 / 2)) * M⁻¹ =
      (1 / 64 : ℂ) • twoFour (1 / 2) ^ 2 := by
    have u := mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
    rw [Matrix.smul_mul, u, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc _ M,
      ← hc, ← Matrix.mul_assoc, Matrix.mul_assoc _ M, u, Matrix.mul_one, sq]
  rw [val] at lim
  have dq : (twoFour (1 / 2) ^ 2).det ≠ 0 := by rw [det_pow]; exact pow_ne_zero _ hh
  have w := tendsto_wickDefect lim (by rw [det_smul]; exact mul_ne_zero (by norm_num) dq)
  rw [wickDefect_smul _ (by norm_num) _ dq, wickDefect_values.1] at w
  have zero := w.congr' (f₂ := fun _ => (0 : ℂ)) ?_
  · have := tendsto_nhds_unique zero tendsto_const_nhds
    norm_num at this
  filter_upwards [(tendsto_det_matrix h₁₁).eventually_ne d₁₁, (tendsto_det_matrix h₂₁).eventually_ne hM,
    (tendsto_det_matrix h₁₂).eventually_ne hM, (tendsto_det_matrix h₂₂).eventually_ne d₂₂]
    with n e₁₁ e₂₁ e₁₂ e₂₂
  have p := (hr n).1
  have p2 := (hs n).1
  have six : ∀ x : ℂ, x ^ 6 = (x ^ 3) ^ 2 := fun x => by ring
  have k₁₁ := key n 0 (2 * r n) ((r n : ℂ) ^ 3) (by linarith)
  have k₂₁ := key n (r n) (2 * r n) ((r n : ℂ) ^ 3) (by linarith)
  have k₁₂ := key n 0 (r n + s n) ((r n : ℂ) ^ 3) (by linarith)
  have k₂₂ := key n (r n) (r n + s n) ((s n : ℂ) ^ 3) (by linarith)
  rw [← six] at k₁₁ k₂₁ k₁₂ k₂₂
  replace e₁₁ := k₁₁ ▸ e₁₁
  replace e₂₁ := k₂₁ ▸ e₂₁
  replace e₁₂ := k₁₂ ▸ e₁₂
  replace e₂₂ := k₂₂ ▸ e₂₂
  refine Eq.trans (congrArg wickDefect ?_) (wickDefect_cycle _ _ _ _ _ _ _ _ _ e₁₁ e₁₂ e₂₁ e₂₂)
  rw [← k₁₁, ← k₂₁, ← k₁₂, ← k₂₂]

/-- A power times nonnegative powers of the logarithm is not `t⁻⁶ (log t)⁻²`. -/
theorem not_powerLog {f : ℝ → ℂ} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n ∧ r n < 1)
    (h0 : Tendsto r atTop (𝓝 0)) {m : ℂ} (hm : m ≠ 0)
    (h : Tendsto (fun n => (r n : ℂ) ^ 6 * (Real.log (1 / r n) : ℂ) ^ 2 * f (2 * r n)) atTop (𝓝 m)) :
    ¬ PowerLog f := by
  have ht : Tendsto (fun n => 2 * r n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.const_mul 2,
      Eventually.of_forall fun n => by have := (hr n).1; simp [this]⟩
  have hu : Tendsto (fun n => -Real.log (2 * r n)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
  rintro (hz | ⟨c, a, i, hc, hl⟩)
  · refine hm (tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_))
    filter_upwards [ht.eventually hz] with n hn
    rw [hn, mul_zero]
  have q := (h.div (hl.comp ht) hc).norm
  -- the quotient is `t^(a+6) L² (log t)^i / 64`
  have e : ∀ᶠ n in atTop, ‖(r n : ℂ) ^ 6 * (Real.log (1 / r n) : ℂ) ^ 2 * f (2 * r n) /
      (f (2 * r n) / (((2 * r n : ℝ) : ℂ) ^ a * (Real.log (2 * r n) : ℂ) ^ i))‖ =
      (2 * r n) ^ (a + 6) / 64 * (-Real.log (2 * r n) + Real.log 2) ^ 2 *
        (-Real.log (2 * r n)) ^ i := by
    filter_upwards [h.eventually_ne hm, hu.eventually_ge_atTop 1] with n hn hn1
    have hf : f (2 * r n) ≠ 0 := right_ne_zero_of_mul hn
    have p := (hr n).1
    have hl : Real.log (1 / r n) = -Real.log (2 * r n) + Real.log 2 := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) p.ne']; ring
    have s : (r n : ℂ) ^ 6 * (Real.log (1 / r n) : ℂ) ^ 2 * f (2 * r n) /
      (f (2 * r n) / (((2 * r n : ℝ) : ℂ) ^ a * (Real.log (2 * r n) : ℂ) ^ i)) =
      (r n : ℂ) ^ 6 * (Real.log (1 / r n) : ℂ) ^ 2 *
        (((2 * r n : ℝ) : ℂ) ^ a * (Real.log (2 * r n) : ℂ) ^ i) := by
      rw [div_div_eq_mul_div]; field_simp; ring
    rw [s, hl]
    have p2 : 0 < 2 * r n := by linarith
    generalize ht2 : 2 * r n = t at *
    simp only [norm_mul, norm_pow, norm_zpow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos p, abs_of_pos p2, sq_abs,
      abs_of_nonpos (show Real.log t ≤ 0 by linarith), zpow_add₀ p2.ne', ← ht2]
    rw [show (2 * r n) ^ (6 : ℤ) = 64 * r n ^ 6 by norm_cast; ring]
    ring
  have q' := q.congr' e
  have L2 : 0 < Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_pos (by norm_num), by linarith [Real.log_two_lt_d9]⟩
  rcases le_or_lt (a + 6) 0 with ha | ha
  · refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_
      (hu.atTop_div_const (show (0 : ℝ) < 64 by norm_num))) _ q'
    filter_upwards [hu.eventually_ge_atTop 1] with n hn
    have p : 0 < 2 * r n := by linarith [(hr n).1]
    set u := -Real.log (2 * r n)
    have b : 1 ≤ (2 * r n) ^ (a + 6) := by
      refine one_le_zpow_of_nonpos₀ p ?_ ha
      rcases le_or_lt (2 * r n) 1 with h1 | h1
      · exact h1
      · have := Real.log_pos h1
        simp only [u] at hn; linarith
    have b2 : u ≤ (u + Real.log 2) ^ 2 := by nlinarith [L2.1]
    have b3 : 1 ≤ u ^ i := one_le_pow₀ hn
    calc u / 64 = 1 / 64 * u * 1 := by ring
      _ ≤ _ := by gcongr
  · have up : Tendsto (fun n => 4 * ((-Real.log (2 * r n)) ^ (i + 2) *
        Real.exp (-(-Real.log (2 * r n))))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (i + 2)).comp hu).const_mul 4
    refine (norm_ne_zero_iff.mpr (div_ne_zero hm hc)) (tendsto_nhds_unique q' (squeeze_zero' ?_ ?_ up))
    · filter_upwards [hu.eventually_ge_atTop 1] with n hn
      have p : 0 < 2 * r n := by linarith [(hr n).1]
      positivity
    · filter_upwards [hu.eventually_ge_atTop 1] with n hn
      have p : 0 < 2 * r n := by linarith [(hr n).1]
      rw [neg_neg, Real.exp_log p]
      set u := -Real.log (2 * r n) with hu'
      have p1 : 2 * r n ≤ 1 := by
        rcases le_or_lt (2 * r n) 1 with h1 | h1
        · exact h1
        · have := Real.log_pos h1
          linarith
      have b : (2 * r n) ^ (a + 6) ≤ 2 * r n := by
        simpa using zpow_le_zpow_right_of_le_one₀ p p1 (show (1 : ℤ) ≤ a + 6 by omega)
      have b2 : (u + Real.log 2) ^ 2 ≤ 4 * u ^ 2 := by nlinarith [L2.1, L2.2]
      have b3 : 0 ≤ u ^ i := by positivity
      calc (2 * r n) ^ (a + 6) / 64 * (u + Real.log 2) ^ 2 * u ^ i
          ≤ (2 * r n) / 1 * (4 * u ^ 2) * u ^ i := by gcongr; norm_num
        _ = _ := by ring

/-- The witness excludes class 3: `t⁶ (log t)² F(t)` has a nonzero limit, which a power with
nonnegative powers of the logarithm cannot have. This is the running of the coupling. -/
theorem LogRunning.not_canonical (h : LogRunning T) : ¬ Canonical T := by
  intro hk
  obtain ⟨V, F, r, s, M, hV, hF, hr, -, h0, -, hM, hc, h₁₁, -⟩ := h.out
  have row : ∃ q : Fin 6, M 0 q ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hM (det_eq_zero_of_row_eq_zero 0 hn)
  obtain ⟨q, hq⟩ := row
  have hq2 : (![2, 2, 1, 1, 1, 1] : Fin 6 → ℂ) q = 2 := by
    have := congrFun (congrFun (hc 2) 0) q
    rw [twoFour, diagonal_mul, mul_diagonal, mul_comm] at this
    exact (mul_left_cancel₀ hq this).symm
  have hd : ∀ b : ℂ, (![b, b, 1, 1, 1, 1] : Fin 6 → ℂ) q = b := by
    intro b
    fin_cases q <;> simp at hq2 ⊢
  have l := (((continuous_apply_apply (0 : Fin 6) q).tendsto _).comp h₁₁)
  refine not_powerLog hr h0 (m := (1 / 64 : ℂ) * M 0 q) (mul_ne_zero (by norm_num) hq)
    (l.congr fun n => ?_) (hk _ (hV 0) _ (hV q) _ (hF 0 q))
  have t0 : timePoint 0 = 0 := by
    ext j; fin_cases j <;> simp [timePoint]
  simp only [Function.comp, Matrix.smul_apply, logFactor, twoFour, mul_diagonal, diagonal_mul, hd, smul_eq_mul,
    Matrix.of_apply, t0]
  simp
  ring

/-! ## 4. The stronger target and its node -/

/-- **Optional stronger target.** `Final`, and almost every vacuum is in none of the three classes
of free theories. -/
def FinalNonfree : Prop :=
  ∃ (tr : Trajectory) (R : Renormalization tr) (v : Vacua), IsLatticeLimit R v ∧
    ∀ᵐ l ∂v.μ, Good (v.T l) ∧ Nonfree (v.T l)

theorem FinalNonfree.final (h : FinalNonfree) : Final := by
  obtain ⟨tr, R, v, hv, hg⟩ := h
  exact ⟨tr, R, v, hv, hg.mono fun _ h => h.1⟩

namespace Programme

variable (P : Programme)

/-- **The node.** Almost every pure sector is in none of the three classes. -/
def NonfreeSectors : Prop := P.AlmostEverySector Nonfree

/-- **First half.** The running of the bilinears in almost every sector.
[OA Sector Wick, Lemma 1 and Lemma 2 (7), extended to the four pairs of points] -/
def RunningSectors : Prop := P.AlmostEverySector LogRunning

/-- **Second half.** In almost every sector a connected four-point function of the bilinears is not
zero. [Four-space: OA Running witness, Theorem 4 (31). Almost every sector: no paper proof found; the
tools are OA Clustered sectors, Theorem 4] -/
def CumulantSectors : Prop := P.AlmostEverySector fun T => ¬ GaussFour T

theorem nonfreeSectors (h : P.RunningSectors) (h' : P.CumulantSectors) : P.NonfreeSectors :=
  fun s e D hD => ((h s e D hD).and (h' s e D hD)).mono fun _ g =>
    ⟨g.2, g.1.not_majoranaPair, g.1.not_canonical⟩

end Programme

/-- The nodes of `final_of_nodes` and `NonfreeSectors` give the stronger target. -/
theorem finalNonfree_of_nodes (P : Programme)
    (c1 : Compactness) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (u02 : P.VacuumNonzero) (u04 : P.UniformBounds)
    (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (mult : P.CurrentMultiplet) (anom : P.AnomalyNonzero)
    (stress : P.StressTranslates) (curl : P.Curl) (rotc : P.RotationsOnCohomology)
    (exp : P.Expansion) (ring : P.Ring) (xi : P.XiNonzero) (all : P.FieldsInSectors)
    (free : P.NonfreeSectors) : FinalNonfree := by
  obtain ⟨tr, R, v, hv, h⟩ := existence_with P Nonfree (c1 P.tr P.R u04) c2 c3 c4 u02 tie null fields e0 loc lor susy mult
    anom stress curl rotc exp ring xi all free
  exact ⟨tr, R, v, hv, h.mono fun l hl => ⟨⟨SYM.wightman hl.1.1, hl.1.2, hl.1.1.a_pos, { hl.1.1 with },
    gapOfTheory (v.T l) hl.1.1⟩, hl.2⟩⟩

end LatticeGap

#print axioms LatticeGap.not_nonfree_of_numbers
#print axioms LatticeGap.Continues.connected
#print axioms LatticeGap.LogRunning.not_majoranaPair
#print axioms LatticeGap.LogRunning.not_canonical
#print axioms LatticeGap.Programme.nonfreeSectors
#print axioms LatticeGap.FinalNonfree.final
#print axioms LatticeGap.finalNonfree_of_nodes
