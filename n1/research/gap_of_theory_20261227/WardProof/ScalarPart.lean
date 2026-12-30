import WardLib.LabelBasics
import WardDag.UnitaryDense
import WardDag.ScalarPart

noncomputable section
open scoped ComplexConjugate
open Complex Matrix MeasureTheory
namespace GoT.WardProof.ScalarPart
open GoT WardLib

/-! ## Unit quaternions -/

theorem euc_val (w : E4) : euc w = !![(w 0 : ℂ) - I * w 3, -(I * w 1) - w 2; -(I * w 1) + w 2, w 0 + I * w 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [euc, tm, pauli, Fin.sum_univ_four] <;> ring_nf <;> simp [I_sq] <;> ring

theorem nsq (w : E4) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_four]
  simp

theorem euc_det (w : E4) : (euc w).det = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [euc_val, Matrix.det_fin_two, nsq]
  simp
  linear_combination -((w 1 : ℂ) ^ 2 + w 3 ^ 2) * I_sq

theorem euc_star (w : E4) : star (euc w) * euc w = ((‖w‖ ^ 2 : ℝ) : ℂ) • (1 : M2) := by
  rw [euc_val, nsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · linear_combination -((w 1 : ℂ) ^ 2 + w 3 ^ 2) * I_sq
  · ring
  · ring
  · linear_combination -((w 1 : ℂ) ^ 2 + w 3 ^ 2) * I_sq

theorem euc_unitary {w : E4} (h : ‖w‖ = 1) : euc w ∈ unitary M2 := by
  have k : star (euc w) * euc w = 1 := by rw [euc_star, h]; simp
  exact unitary.mem_iff.mpr ⟨k, mul_eq_one_comm.mp k⟩

theorem of_unitary (A : SL2) (h : A.1 ∈ unitary M2) : ∃ w : E4, ‖w‖ = 1 ∧ A.1 = euc w := by
  have e : star A.1 = A.1.adjugate := by
    have k := (unitary.mem_iff.mp h).1
    calc star A.1 = star A.1 * (A.1 * A.1.adjugate) := by rw [Matrix.mul_adjugate, A.2, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, k, one_mul]
  have e0 := congrFun (congrFun e 0) 0
  have e1 := congrFun (congrFun e 0) 1
  simp [star_eq_conjTranspose, Matrix.adjugate_fin_two] at e0 e1
  have dt := A.2
  rw [Matrix.det_fin_two, ← e0, show A.1 0 1 = -conj (A.1 1 0) by rw [e1, neg_neg]] at dt
  have dt' := congrArg re dt
  simp at dt'
  refine ⟨!₂[(A.1 0 0).re, -(A.1 1 0).im, (A.1 1 0).re, -(A.1 0 0).im], ?_, ?_⟩
  · refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [nsq]; simp; linarith
  · rw [euc_val]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Complex.ext_iff]
    · have : A.1 0 1 = -conj (A.1 1 0) := by rw [e1, neg_neg]
      simp [this, Complex.ext_iff]
    · simp [Complex.ext_iff]
    · simp [← e0, Complex.ext_iff]

/-- The product of quaternions. -/
def qm (x y : E4) : E4 := !₂[x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3,
  x 0 * y 1 + x 1 * y 0 + (x 2 * y 3 - x 3 * y 2), x 0 * y 2 + x 2 * y 0 + (x 3 * y 1 - x 1 * y 3),
  x 0 * y 3 + x 3 * y 0 + (x 1 * y 2 - x 2 * y 1)]

theorem euc_qm (x y : E4) : euc (qm x y) = euc x * euc y := by
  rw [euc_val, euc_val, euc_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qm, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [I_sq] <;> ring

theorem norm_qm (x y : E4) : ‖qm x y‖ = ‖x‖ * ‖y‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, nsq, nsq, nsq]; simp [qm]; ring

def left (w : E4) (h : ‖w‖ = 1) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := qm w
      map_add' := fun x y => by ext i; fin_cases i <;> simp [qm] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [qm] <;> ring
      norm_map' := fun x => by change ‖qm w x‖ = _; rw [norm_qm, h, one_mul] } rfl

def right (w : E4) (h : ‖w‖ = 1) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => qm x w
      map_add' := fun x y => by ext i; fin_cases i <;> simp [qm] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [qm] <;> ring
      norm_map' := fun x => by change ‖qm x w‖ = _; rw [norm_qm, h, mul_one] } rfl

/-! ## The average over `SU(2) × SU(2)` -/

theorem unit_norm {x : E4} (h : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The direction of `x`, as a unitary matrix. -/
def u (x : E4) : SL2 := if h : x = 0 then 1 else ⟨euc (‖x‖⁻¹ • x), by rw [euc_det, unit_norm h]; simp⟩

theorem euc_smul (c : ℝ) (x : E4) : euc (c • x) = (c : ℂ) • euc x := by
  simp only [euc, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul, ofReal_mul]

theorem u_val {x : E4} (h : x ≠ 0) : (u x).1 = ((‖x‖⁻¹ : ℝ) : ℂ) • euc x := by
  rw [u, dif_neg h]; exact euc_smul _ _

theorem u_unitary (x : E4) : (u x).1 ∈ unitary M2 := by
  by_cases h : x = 0
  · rw [u, dif_pos h]; exact one_mem (unitary M2)
  · rw [u, dif_neg h]; exact euc_unitary (unit_norm h)

theorem u_left (w : E4) (h : ‖w‖ = 1) (A : SL2) (hA : A.1 = euc w) {x : E4} (hx : x ≠ 0) :
    u (left w h x) = A * u x := by
  have h0 : left w h x ≠ 0 := by simpa using hx
  apply Subtype.ext
  rw [u_val h0, (left w h).norm_map, SpecialLinearGroup.coe_mul, u_val hx, hA, Matrix.mul_smul, ← euc_qm]
  rfl

theorem u_right (w : E4) (h : ‖w‖ = 1) (A : SL2) (hA : A.1 = euc w) {x : E4} (hx : x ≠ 0) :
    u (right w h x) = u x * A := by
  have h0 : right w h x ≠ 0 := by simpa using hx
  apply Subtype.ext
  rw [u_val h0, (right w h).norm_map, SpecialLinearGroup.coe_mul, u_val hx, hA, Matrix.smul_mul, ← euc_qm]
  rfl

theorem u_meas (i j) : Measurable fun x => (u x).1 i j := by
  have e : (fun x => (u x).1 i j) = fun x : E4 => if x = 0 then (1 : M2) i j else ((‖x‖⁻¹ : ℝ) : ℂ) * euc x i j := by
    funext x
    split_ifs with h
    · rw [u, dif_pos h]; rfl
    · rw [u_val h]; rfl
  rw [e]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const (.mul (by fun_prop) ?_)
  simp only [euc, Matrix.sum_apply, Matrix.smul_apply]
  fun_prop

/-- Haar measure on `SU(2)` in disguise. -/
def μ₁ : Measure E4 := volume.restrict (Metric.ball 0 1)
instance : IsFiniteMeasure μ₁ := ⟨by rw [μ₁, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
def ν : Measure (E4 × E4) := μ₁.prod μ₁
instance : IsFiniteMeasure ν := by unfold ν; infer_instance

theorem ν_pos : (ν Set.univ).toReal ≠ 0 := by
  have h1 : μ₁ Set.univ ≠ 0 := by
    rw [μ₁, Measure.restrict_apply_univ]; exact (Metric.measure_ball_pos _ _ one_pos).ne'
  refine ENNReal.toReal_ne_zero.mpr ⟨?_, measure_ne_top _ _⟩
  rw [ν, ← Set.univ_prod_univ, Measure.prod_prod]
  exact mul_ne_zero h1 h1

def m (f : SL2 × SL2 → ℂ) : ℂ := ((ν Set.univ).toReal : ℂ)⁻¹ * ∫ p, f (u p.1, u p.2) ∂ν

/-- Polynomial functions on `SL2 × SL2`. -/
def Pol (f : SL2 × SL2 → ℂ) : Prop := ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ, ∀ g, f g = p.eval (entries g.1 g.2)

theorem Pol.add {f g} (hf : Pol f) (hg : Pol g) : Pol fun x => f x + g x := by
  obtain ⟨p, h⟩ := hf; obtain ⟨q, k⟩ := hg
  exact ⟨p + q, fun x => by simp only [h, k, map_add]⟩
theorem Pol.mul {f g} (hf : Pol f) (hg : Pol g) : Pol fun x => f x * g x := by
  obtain ⟨p, h⟩ := hf; obtain ⟨q, k⟩ := hg
  exact ⟨p * q, fun x => by simp only [h, k, map_mul]⟩
theorem Pol.const (c : ℂ) : Pol fun _ => c := ⟨.C c, fun _ => by simp⟩
theorem Pol.sum {ι} (s : Finset ι) {f : ι → SL2 × SL2 → ℂ} (h : ∀ i, Pol (f i)) : Pol fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pol.const 0
  | insert a s has ih => simp only [Finset.sum_insert has]; exact (h a).add ih

theorem Pol.inv {f} (hf : Pol f) : Pol fun g => f g⁻¹ := by
  obtain ⟨p, h⟩ := hf
  simp only [h]
  clear h
  induction p using MvPolynomial.induction_on with
  | C a => simpa using Pol.const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    have X (i) : Pol fun g => entries g.1 g.2 i := ⟨.X i, fun g => by simp⟩
    have N {f} (hf : Pol f) : Pol fun g => -f g := by simpa using (Pol.const (-1)).mul hf
    obtain ⟨b, i, j⟩ := i
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [entries, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    · simpa [entries] using X (false, 1, 1)
    · simpa [entries] using N (X (false, 0, 1))
    · simpa [entries] using N (X (false, 1, 0))
    · simpa [entries] using X (false, 0, 0)
    · simpa [entries] using X (true, 1, 1)
    · simpa [entries] using N (X (true, 0, 1))
    · simpa [entries] using N (X (true, 1, 0))
    · simpa [entries] using X (true, 0, 0)

theorem Pol.integrable {f} (hf : Pol f) : Integrable (fun p : E4 × E4 => f (u p.1, u p.2)) ν := by
  obtain ⟨p, h⟩ := hf
  simp only [h]
  clear h
  have key : (Measurable fun x : E4 × E4 => p.eval (entries (u x.1) (u x.2))) ∧
      ∃ C : ℝ, ∀ x : E4 × E4, ‖p.eval (entries (u x.1) (u x.2))‖ ≤ C := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa using ⟨‖a‖, le_rfl⟩
    | add p q hp hq =>
      obtain ⟨a, C, b⟩ := hp
      obtain ⟨a', C', b'⟩ := hq
      simp only [map_add]
      exact ⟨a.add a', C + C', fun x => (norm_add_le _ _).trans (add_le_add (b x) (b' x))⟩
    | mul_X p i hp =>
      obtain ⟨a, C, b⟩ := hp
      simp only [map_mul, MvPolynomial.eval_X]
      refine ⟨a.mul ?_, C, fun x => ?_⟩
      · obtain ⟨c, i, j⟩ := i
        cases c
        · simpa [entries] using (u_meas i j).comp measurable_snd
        · simpa [entries] using (u_meas i j).comp measurable_fst
      · rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (b x)
        rw [entries]
        split_ifs
        · exact entry_norm_bound_of_unitary (u_unitary _) _ _
        · exact entry_norm_bound_of_unitary (u_unitary _) _ _
  obtain ⟨a, C, b⟩ := key
  exact Integrable.mono' (integrable_const C) a.aestronglyMeasurable (Filter.Eventually.of_forall b)

theorem m_const (c : ℂ) : m (fun _ => c) = c := by
  have := ν_pos
  rw [m, integral_const, Measure.real, Complex.real_smul, inv_mul_cancel_left₀ (by exact_mod_cast this)]

theorem m_add {f g} (hf : Pol f) (hg : Pol g) : m (fun x => f x + g x) = m f + m g := by
  rw [m, m, m, integral_add hf.integrable hg.integrable, mul_add]

theorem m_mul (c : ℂ) (f) : m (fun x => c * f x) = c * m f := by
  rw [m, m, integral_const_mul]; ring

theorem m_sum {ι} (s : Finset ι) {f : ι → SL2 × SL2 → ℂ} (h : ∀ i, Pol (f i)) (c : ι → ℂ) :
    m (fun x => ∑ i ∈ s, f i x * c i) = ∑ i ∈ s, m (f i) * c i := by
  rw [m, integral_finset_sum _ fun i _ => (h i).integrable.mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, m]; ring

/-- The average does not see a change of variables that is an isometry in both factors. -/
theorem m_move (f : SL2 × SL2 → ℂ) (R R' : E4 ≃ₗᵢ[ℝ] E4) (t t' : SL2 → SL2)
    (h : ∀ x, x ≠ 0 → u (R x) = t (u x)) (h' : ∀ x, x ≠ 0 → u (R' x) = t' (u x)) :
    m (fun g => f (t g.1, t' g.2)) = m f := by
  have mp (R : E4 ≃ₗᵢ[ℝ] E4) : MeasurePreserving R μ₁ μ₁ := by
    have := R.measurePreserving.restrict_preimage (s := Metric.ball (0 : E4) 1) measurableSet_ball
    rwa [LinearIsometryEquiv.preimage_ball, map_zero] at this
  have mm : MeasurePreserving (Prod.map R R') ν ν := (mp R).prod (mp R')
  have ne : ∀ᵐ x ∂μ₁, x ≠ 0 := ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))
  have n1 : ∀ᵐ p ∂ν, p.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae ne
  have n2 : ∀ᵐ p ∂ν, p.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae ne
  let e : E4 × E4 ≃ᵐ E4 × E4 := MeasurableEquiv.prodCongr R.toHomeomorph.toMeasurableEquiv R'.toHomeomorph.toMeasurableEquiv
  have k := MeasurePreserving.integral_comp' (f := e) (μ := ν) (ν := ν) mm fun p => f (u p.1, u p.2)
  rw [m, m, ← k]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [n1, n2] with p a b
  change f (t (u p.1), t' (u p.2)) = f (u (R p.1), u (R' p.2))
  rw [h _ a, h' _ b]

theorem m_left (f) (g : SL2 × SL2) (h : g.1.1 ∈ unitary M2) (h' : g.2.1 ∈ unitary M2) : m (fun x => f (g * x)) = m f := by
  obtain ⟨w, hw, e⟩ := of_unitary _ h
  obtain ⟨w', hw', e'⟩ := of_unitary _ h'
  exact m_move f (left w hw) (left w' hw') (g.1 * ·) (g.2 * ·) (fun _ => u_left _ _ _ e) fun _ => u_left _ _ _ e'

theorem m_right (f) (g : SL2 × SL2) (h : g.1.1 ∈ unitary M2) (h' : g.2.1 ∈ unitary M2) : m (fun x => f (x * g)) = m f := by
  obtain ⟨w, hw, e⟩ := of_unitary _ h
  obtain ⟨w', hw', e'⟩ := of_unitary _ h'
  exact m_move f (right w hw) (right w' hw') (· * g.1) (· * g.2) (fun _ => u_right _ _ _ e) fun _ => u_right _ _ _ e'

/-! ## Averages of labels -/

variable {T : Theory}

theorem coords (h : Core T) (n : ℕ) : ∃ (d : ℕ) (b : Fin d → T.L) (c : Fin d → T.L →ₗ[ℂ] ℂ), (∀ i, b i ∈ T.dim n) ∧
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

theorem average (h : Core T) (F : T.L → SL2 × SL2 → T.L) (add : ∀ V W g, F (V + W) g = F V g + F W g)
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

theorem rot_pol (h : Core T) (V) (ℓ : T.L →ₗ[ℂ] ℂ) : Pol fun g => ℓ (T.rot g V) := by
  obtain ⟨p, hp⟩ := h.rot_poly V ℓ
  exact ⟨p, fun g => hp g.1 g.2⟩

/-- An identity of polynomial functions holds if it holds for unitary pairs. -/
theorem dense (D : Ward.UnitaryDense) {f f' : SL2 × SL2 → ℂ} (hf : Pol f) (hf' : Pol f')
    (e : ∀ g, g.1.1 ∈ unitary M2 → g.2.1 ∈ unitary M2 → f g = f' g) (g) : f g = f' g := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hf'
  obtain ⟨A, B⟩ := g
  have k (A B : SL2) (hA : A.1 ∈ unitary M2) (hB : B.1 ∈ unitary M2) : (p - q).eval (entries A B) = 0 := by
    have a := hp (A, B)
    have b := hq (A, B)
    have c := e (A, B) hA hB
    dsimp only at a b
    rw [map_sub, ← a, ← b, c, sub_self]
  have a := hp (A, B)
  have b := hq (A, B)
  dsimp only at a b
  have c := D (p - q) k A B
  rw [a, b]
  rw [map_sub] at c
  exact sub_eq_zero.mp c

theorem rot_mul (g g' : SL2 × SL2) (V : T.L) : T.rot (g * g') V = T.rot g (T.rot g' V) := by
  rw [map_mul]; rfl

end GoT.WardProof.ScalarPart

namespace GoT
open WardLib WardProof.ScalarPart in
theorem WardProof.ScalarPart (D : Ward.UnitaryDense) : Ward.ScalarPart := fun T h => by
  refine ⟨?_, fun n => ?_⟩
  · obtain ⟨p, hp, pd⟩ := average h (fun V g => T.rot g V) (fun V W g => map_add _ _ _) (fun c V g => map_smul _ _ _)
      (fun V => (h.dim_top V).imp fun n hn g => h.rot_dim _ _ _ hn) (rot_pol h)
    refine ⟨p, fun g V => dual_ext fun ℓ => ?_, fun g V => dual_ext fun ℓ => ?_, fun V hV => dual_ext fun ℓ => ?_,
      fun n V hV => pd V n fun g => h.rot_dim _ _ _ hV⟩
    · refine dense D (f' := fun _ => ℓ (p V)) (rot_pol h V (ℓ ∘ₗ p)) (Pol.const _) (fun g a b => ?_) g
      change ℓ (p (T.rot g V)) = ℓ (p V)
      rw [hp, hp]
      simp only [← rot_mul]
      exact m_right (fun x => ℓ (T.rot x V)) g a b
    · refine dense D (f' := fun _ => ℓ (p V)) (rot_pol h (p V) ℓ) (Pol.const _) (fun g a b => ?_) g
      change (ℓ ∘ₗ T.rot g) (p V) = ℓ (p V)
      rw [hp, hp]
      simp only [LinearMap.comp_apply, ← rot_mul]
      exact m_left (fun x => ℓ (T.rot x V)) g a b
    · rw [hp]; simp only [hV, m_const]
  · obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (T.dim n).subtype (Submodule.ker_subtype _)
    have πv (V) (hV : V ∈ T.dim n) : (π V : T.L) = V := congrArg Subtype.val (LinearMap.congr_fun hπ ⟨V, hV⟩)
    obtain ⟨p, hp, pd⟩ := average h (fun V g => T.rot g (π (T.rot g⁻¹ V) : T.L))
      (fun V W g => by simp only [map_add, Submodule.coe_add]) (fun c V g => by simp only [map_smul, Submodule.coe_smul])
      (fun V => ⟨n, fun g => h.rot_dim _ _ _ (π _).2⟩) (fun V ℓ => by
        obtain ⟨k, hk⟩ := h.dim_top V
        obtain ⟨d, b, c, hb, hc⟩ := coords h k
        have e (g) : ℓ (T.rot g (π (T.rot g⁻¹ V) : T.L)) = ∑ i, c i (T.rot g⁻¹ V) * ℓ (T.rot g (π (b i) : T.L)) := by
          conv_lhs => rw [hc _ (h.rot_dim g⁻¹ k V hk)]
          simp only [map_sum, map_smul, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul]
        simp only [e]
        exact Pol.sum _ fun i => (rot_pol h V (c i)).inv.mul (rot_pol h _ ℓ))
    refine ⟨p, fun g V => dual_ext fun ℓ => ?_, fun V => pd V n fun g => h.rot_dim _ _ _ (π _).2, fun V hV => dual_ext fun ℓ => ?_⟩
    · refine dense D (rot_pol h V (ℓ ∘ₗ p)) (rot_pol h (p V) ℓ) (fun g a b => ?_) g
      change ℓ (p (T.rot g V)) = (ℓ ∘ₗ T.rot g) (p V)
      rw [hp, hp, ← m_left _ g a b]
      simp only [LinearMap.comp_apply, ← rot_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    · rw [hp]
      have e (g) : T.rot g (π (T.rot g⁻¹ V) : T.L) = V := by
        rw [πv _ (h.rot_dim _ _ _ hV), ← rot_mul, mul_inv_cancel, map_one]; rfl
      simp only [e, m_const]
end GoT
