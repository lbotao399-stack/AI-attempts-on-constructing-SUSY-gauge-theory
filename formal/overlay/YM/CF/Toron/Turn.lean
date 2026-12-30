import YM.CF.Matter.Rep

/-!
# A small rotation about the axis of a given element of SU(2)

For `H` in `SU(2)` put `X = H - H*`. It is traceless and anti-Hermitian, so `1+δX` is a
positive multiple of an element of `SU(2)`. We call this element `turn δ H`. It is conjugated
when `H` is, it is close to one, and it depends on `H` in a Lipschitz way.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open SU
open scoped Matrix.Norms.Frobenius

/-- The square of the length of `H - H*`, that is `4 sin²φ` if `H` has eigenvalues `e^{±iφ}`. -/
def spread (H : E) : ℝ := 4*((fund H 0 0).im^2+Complex.normSq (fund H 0 1))
/-- `1+δ(H-H*)`. -/
def raw (δ : ℝ) (H : E) : Op F := 1+(δ:ℂ) • (fund H-star (fund H))
def size (δ : ℝ) (H : E) : ℝ := 1+δ^2*spread H

lemma spread_nonneg (H : E) : 0 ≤ spread H := by
  unfold spread; have := Complex.normSq_nonneg (fund H 0 1); positivity
lemma size_one (δ : ℝ) (H : E) : 1 ≤ size δ H := by
  unfold size; have := mul_nonneg (sq_nonneg δ) (spread_nonneg H); linarith

lemma corner (H : E) : fund H 1 1=star (fund H 0 0) ∧ fund H 1 0= -star (fund H 0 1) := by
  have h : star (fund H)=(fund H).adjugate := by
    have h1 : star (fund H)*fund H=1 := (fund_U H).1
    have h2 : fund H*(fund H).adjugate=1 := by rw [Matrix.mul_adjugate,fund_det,one_smul]
    calc star (fund H)=star (fund H)*(fund H*(fund H).adjugate) := by rw [h2,mul_one]
      _ = _ := by rw [← mul_assoc,h1,one_mul]
  rw [Matrix.adjugate_fin_two] at h
  have a := congr_fun (congr_fun h 0) 0
  have b := congr_fun (congr_fun h 1) 0
  simp [Matrix.star_apply] at a b
  exact ⟨by simpa using a.symm,by rw [Complex.star_def,b,neg_neg]⟩

lemma length (H : E) : Complex.normSq (fund H 0 0)+Complex.normSq (fund H 0 1)=1 := by
  have h := fund_det H
  rw [Matrix.det_fin_two,(corner H).1,(corner H).2] at h
  have e : ((Complex.normSq (fund H 0 0)+Complex.normSq (fund H 0 1):ℝ):ℂ)=1 := by
    push_cast; rw [← Complex.mul_conj,← Complex.mul_conj]; rw [← h]; simp
  exact_mod_cast e

lemma raw_mul_star (δ : ℝ) (H : E) : raw δ H*star (raw δ H)=(size δ H:ℂ) • 1 := by
  obtain ⟨a,b⟩ := corner H
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [raw,size,spread,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,a,b] <;>
    apply Complex.ext <;> simp [Complex.normSq_apply,pow_two] <;> ring
lemma raw_det (δ : ℝ) (H : E) : (raw δ H).det=(size δ H:ℂ) := by
  obtain ⟨a,b⟩ := corner H
  rw [Matrix.det_fin_two]
  simp [raw,size,spread,Matrix.star_apply,a,b]
  apply Complex.ext <;> simp [Complex.normSq_apply,pow_two] <;> ring

/-- The rotation by a small angle about the axis of `H`. -/
def turn (δ : ℝ) (H : E) : E :=
  ⟨⟨(((Real.sqrt (size δ H))⁻¹:ℝ):ℂ) • raw δ H,by
    have hs : 0<size δ H := zero_lt_one.trans_le (size_one δ H)
    have e : (((Real.sqrt (size δ H))⁻¹:ℝ):ℂ)*(((Real.sqrt (size δ H))⁻¹:ℝ):ℂ)*(size δ H:ℂ)=1 := by
      rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_one]; congr 1
      rw [← mul_inv,Real.mul_self_sqrt hs.le,inv_mul_cancel₀ hs.ne']
    have k : ((((Real.sqrt (size δ H))⁻¹:ℝ):ℂ) • raw δ H)*star ((((Real.sqrt (size δ H))⁻¹:ℝ):ℂ) • raw δ H)=1 := by
      rw [star_smul,smul_mul_smul_comm,raw_mul_star,smul_smul,Complex.star_def,Complex.conj_ofReal,e,one_smul]
    exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp k,k⟩⟩,by
    have hs : 0<size δ H := zero_lt_one.trans_le (size_one δ H)
    change ((((Real.sqrt (size δ H))⁻¹:ℝ):ℂ) • raw δ H).det=1
    rw [Matrix.det_smul,raw_det,Fintype.card_fin,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_one]; congr 1
    rw [inv_pow,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']⟩

lemma turn_fund (δ : ℝ) (H : E) : fund (turn δ H)=(((Real.sqrt (size δ H))⁻¹:ℝ):ℂ) • raw δ H := rfl

lemma raw_conj (δ : ℝ) (g H : E) : raw δ (g*H*g⁻¹)=fund g*raw δ H*star (fund g) := by
  unfold raw
  rw [fund_mul,fund_mul,fund_inv,star_mul,star_mul,star_star]
  have h : fund g*star (fund g)=1 := (fund_U g).2
  rw [mul_add,add_mul,mul_one,h,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]; simp only [mul_assoc]
lemma size_conj (δ : ℝ) (g H : E) : size δ (g*H*g⁻¹)=size δ H := by
  have h := raw_det δ (g*H*g⁻¹)
  rw [raw_conj,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,(fund_U g).2,Matrix.det_one,one_mul,raw_det] at h
  exact_mod_cast h.symm
theorem turn_conj (δ : ℝ) (g H : E) : turn δ (g*H*g⁻¹)=g*turn δ H*g⁻¹ := by
  apply group.mat_injective
  change fund _=fund _
  rw [turn_fund,fund_mul,fund_mul,turn_fund,size_conj,raw_conj,mul_smul_comm,smul_mul_assoc,fund_inv]

lemma spread_trace (H : E) : spread H=4*(1-(fund H 0 0).re^2) := by
  have h := length H
  rw [Complex.normSq_apply (fund H 0 0)] at h
  unfold spread; linarith
lemma entry_le (A : Op F) (i j : F) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  refine Real.le_sqrt_of_sq_le ?_
  simp_rw [Real.rpow_two]
  exact (Finset.single_le_sum (f:=fun j => ‖A i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun i => ∑ j,‖A i j‖^2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
lemma trace_le (H : E) : |(fund H 0 0).re| ≤ 1 := by
  have h := length H
  rw [Complex.normSq_apply (fund H 0 0)] at h
  have := Complex.normSq_nonneg (fund H 0 1)
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [mul_self_nonneg (fund H 0 0).im])
lemma spread_sub (H K : E) : |spread H-spread K| ≤ 8*‖fund H-fund K‖ := by
  have h : |(fund H 0 0).re-(fund K 0 0).re| ≤ ‖fund H-fund K‖ := by
    have := (Complex.abs_re_le_norm ((fund H-fund K) 0 0)).trans (entry_le _ 0 0)
    simpa using this
  have e : spread H-spread K=4*((fund H 0 0).re+(fund K 0 0).re)*((fund K 0 0).re-(fund H 0 0).re) := by
    rw [spread_trace,spread_trace]; ring
  rw [e,abs_mul,abs_mul,abs_sub_comm]
  have h2 : |(fund H 0 0).re+(fund K 0 0).re| ≤ 2 := (abs_add_le _ _).trans (by linarith [trace_le H,trace_le K])
  rw [abs_of_pos (by norm_num : (0:ℝ)<4)]
  calc 4 * |(fund H 0 0).re+(fund K 0 0).re| * |(fund H 0 0).re-(fund K 0 0).re| ≤ 4*2*‖fund H-fund K‖ := by gcongr
    _ = _ := by ring

lemma fund_norm (H : E) : ‖fund H‖ ≤ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [Gauge.frob_sq,(fund_U H).2]; simp [Matrix.trace]; norm_num
lemma root_sub {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) : |(Real.sqrt q)⁻¹-(Real.sqrt r)⁻¹| ≤ |q-r| := by
  have a : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq
  have b : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr
  have e : (Real.sqrt q)⁻¹-(Real.sqrt r)⁻¹=(Real.sqrt r-Real.sqrt q)/(Real.sqrt q*Real.sqrt r) := by field_simp
  have f : q-r=(Real.sqrt q-Real.sqrt r)*(Real.sqrt q+Real.sqrt r) := by
    nlinarith [Real.sq_sqrt (zero_le_one.trans hq),Real.sq_sqrt (zero_le_one.trans hr)]
  rw [e,f,abs_div,abs_of_pos (show 0<Real.sqrt q*Real.sqrt r by positivity),abs_mul,abs_sub_comm]
  refine (div_le_self (abs_nonneg _) (by nlinarith)).trans (le_mul_of_one_le_right (abs_nonneg _) ?_)
  rw [abs_of_pos (by linarith)]; linarith

/-- `turn δ H` depends on `H` in a Lipschitz way, with a constant of order `δ`. -/
theorem turn_sub {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (H K : E) :
    ‖fund (turn δ H)-fund (turn δ K)‖ ≤ 60*δ*‖fund H-fund K‖ := by
  set d := ‖fund H-fund K‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hs (A : Op F) : ‖star A‖=‖A‖ := by rw [Matrix.star_eq_conjTranspose,Matrix.frobenius_norm_conjTranspose]
  have r1 : ‖raw δ H-raw δ K‖ ≤ 2*δ*d := by
    have e : raw δ H-raw δ K=(δ:ℂ) • ((fund H-fund K)-star (fund H-fund K)) := by
      unfold raw; rw [star_sub,add_sub_add_left_eq_sub,← smul_sub]; congr 1; abel
    rw [e,norm_smul,Complex.norm_real,Real.norm_of_nonneg h0]
    have := (norm_sub_le (fund H-fund K) (star (fund H-fund K))); rw [hs] at this
    nlinarith
  have r2 : ‖raw δ K‖ ≤ 6 := by
    unfold raw
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg h0]
    have a : ‖(1:Op F)‖ ≤ 2 := fund_norm 1
    have b := norm_sub_le (fund K) (star (fund K)); rw [hs] at b
    have c := fund_norm K
    nlinarith [norm_nonneg (fund K-star (fund K))]
  have r3 : |(Real.sqrt (size δ H))⁻¹-(Real.sqrt (size δ K))⁻¹| ≤ 8*δ*d := by
    refine (root_sub (size_one δ H) (size_one δ K)).trans ?_
    have e : size δ H-size δ K=δ^2*(spread H-spread K) := by unfold size; ring
    rw [e,abs_mul,abs_of_nonneg (sq_nonneg δ)]
    have := mul_le_mul_of_nonneg_left (spread_sub H K) (sq_nonneg δ)
    refine this.trans ?_
    have : δ^2 ≤ δ := by nlinarith
    nlinarith
  have r4 : |(Real.sqrt (size δ H))⁻¹| ≤ 1 := by
    have a : 1 ≤ Real.sqrt (size δ H) := Real.one_le_sqrt.mpr (size_one δ H)
    rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ a
  rw [turn_fund,turn_fund]
  have e (a b : ℂ) (A B : Op F) : a • A-b • B=a • (A-B)+(a-b) • B := by rw [smul_sub,sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have a := mul_le_mul r4 r1 (norm_nonneg _) zero_le_one
  have b := mul_le_mul r3 r2 (norm_nonneg _) (by positivity)
  have c := mul_nonneg h0 hd0
  linarith

lemma turn_one (δ : ℝ) : turn δ 1=1 := by
  apply group.mat_injective
  change fund _=fund _
  rw [turn_fund]
  have a : raw δ 1=1 := by unfold raw; rw [fund_one,star_one,sub_self,smul_zero,add_zero]
  have b : size δ 1=1 := by unfold size spread; rw [fund_one]; simp
  rw [a,b,fund_one]; simp
theorem turn_near {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (H : E) : ‖fund (turn δ H)-1‖ ≤ 240*δ := by
  have h := turn_sub h0 h1 H 1
  rw [turn_one] at h
  have a : ‖fund H-fund 1‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith [fund_norm H,fund_norm 1])
  refine h.trans ?_
  nlinarith

lemma turn_cont (δ : ℝ) : Continuous (turn δ) := by
  have hr : Continuous fun H : E => raw δ H :=
    by
    have h : Continuous fun H : E => fund H-star (fund H) := fund_cont.sub (continuous_star.comp fund_cont)
    exact continuous_const.add (h.const_smul (δ:ℂ))
  have hq : Continuous fun H : E => size δ H := by
    have h : Continuous fun H : E => fund H 0 0 := (continuous_apply_apply 0 0).comp fund_cont
    have k : Continuous fun H : E => fund H 0 1 := (continuous_apply_apply 0 1).comp fund_cont
    unfold size spread; exact continuous_const.add (continuous_const.mul (continuous_const.mul
      (((Complex.continuous_im.comp h).pow 2).add (Complex.continuous_normSq.comp k))))
  have hs : Continuous fun H : E => (((Real.sqrt (size δ H))⁻¹:ℝ):ℂ) :=
    Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp hq).inv₀ fun H =>
      (Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_one δ H))).ne')
  exact Continuous.subtype_mk (Continuous.subtype_mk (hs.smul hr) _) _
end YM.CF.Toron
end
