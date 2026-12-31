import TargetReconstruction.Rotation.PolyInterp

/-! # Uniform approximation on the real sphere -/

namespace TargetReconstruction.Rotation.Poly
open MeasureTheory Complex Filter Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

open MvPolynomial

def sp (x : Space) : Dir := WithLp.toLp 2 fun i : Fin 3 => x i.castSucc

lemma norm_sp (x : Space) : ‖sp x‖^2 + (x 3)^2 = ‖x‖^2 := by
  rw [← norm_sum, ← norm_sum x, Fin.sum_univ_castSucc (n:=3)]
  rfl

private lemma meridian (x : Space) (hx : ‖x‖ = 1) :
    ∃ (e : Dir) (u t : ℂ), ‖e‖ = 1 ∧ ‖u‖ ≤ 1 ∧ ‖t‖ ≤ 1 ∧ u^2+t^2=1 ∧
      (fun i => (x i : ℂ)) = pt u t e := by
  obtain ⟨e,he,he'⟩ : ∃ e : Dir, ‖e‖ = 1 ∧ ‖sp x‖ • e = sp x := by
    by_cases h : sp x = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    exact ⟨_,NormedSpace.norm_normalize h,NormedSpace.norm_smul_normalize _⟩
  have hn := norm_sp x
  rw [hx,one_pow] at hn
  refine ⟨e, ‖sp x‖, x 3, he, ?_, ?_, by exact_mod_cast hn, ?_⟩
  · rw [norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (x 3)]
  · rw [norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg ‖sp x‖]
  funext i
  cases i using Fin.lastCases with
  | last => rw [pt_tm]; rfl
  | cast i =>
    rw [pt_sp, ← ofReal_mul]
    exact congrArg ofReal (congrArg (fun y : Dir => y i) he'.symm)

private lemma trim (d : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : MP, p.totalDegree ≤ d+1 →
    ∀ r B : ℝ, 2 ≤ r → 0 ≤ B → Tube p r B → ∃ L : MP, L.totalDegree ≤ d ∧
    Tube L r ((1+M)*B) ∧ ∀ x : Space, ‖x‖ = 1 →
      ‖at' p (fun i => x i) - at' L (fun i => x i)‖ ≤ M * B / r^(d+1) := by
  obtain ⟨M,hM,k⟩ := coeff_bound d
  refine ⟨M,hM,fun p hp r B hr hB H => ?_⟩
  obtain ⟨L,hL,h⟩ := split hp
  have hr0 : 0 < r := by linarith
  have est (e : Dir) (he : ‖e‖ = 1) (u t : ℂ) (hut : u^2+t^2=1)
      (s : ℝ) (hu : ‖u‖ ≤ s) (ht : ‖t‖ ≤ s) :
      ‖at' p (pt u t e) - at' L (pt u t e)‖ ≤ s^(d+1) * (M * B / r^(d+1)) := by
    obtain ⟨a,b,h'⟩ := h e he
    have hs := (norm_nonneg _).trans hu
    unfold at'
    rw [h' u t hut, add_assoc, add_sub_cancel_left]
    apply (norm_add_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (k p L hL r B hr hB H e he a b h') (by positivity))
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg _))
    rw [pow_succ']
    gcongr
  refine ⟨L,hL,?_,?_⟩
  · intro η hlo hhi e he
    have hη := Real.exp_le_exp.mp (show Real.exp 0 ≤ Real.exp η by rw [Real.exp_zero]; linarith)
    have hs := Real.sinh_nonneg_iff.mpr hη
    have hc := Real.cosh_pos η
    have ha : Real.cosh η + Real.sinh η = Real.exp η := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    have q := quad η 1 (by norm_num)
    rw [ofReal_one,one_mul] at q
    have H' := est e he _ _ q r
      (by rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg hs]; linarith)
      (by rw [norm_real,Real.norm_of_nonneg hc.le]; linarith)
    rw [← tube_eq, mul_div_cancel₀ _ (pow_ne_zero _ hr0.ne')] at H'
    have g := norm_sub_le (at' p (tubePoint η e)) (at' p (tubePoint η e) - at' L (tubePoint η e))
    rw [sub_sub_cancel] at g
    linarith [H η hlo hhi e he]
  · intro x hx
    obtain ⟨e,u,t,he,hu,ht,hq,hx'⟩ := meridian x hx
    rw [hx']
    simpa using est e he u t hq 1 hu ht

lemma bound : PolynomialBound := by
  intro d
  induction d with
  | zero =>
    exact ⟨0, fun p hp r B _ _ _ => ⟨p,by omega,by simp⟩⟩
  | succ d ih =>
    by_cases hd : d+1 ≤ 3
    · exact ⟨0, fun p hp r B _ _ _ => ⟨p,hp.trans hd,by simp⟩⟩
    obtain ⟨C,hC⟩ := ih
    obtain ⟨M,hM,h⟩ := trim d
    refine ⟨M+C*(1+M),fun p hp r B hr hB H => ?_⟩
    obtain ⟨L,hL,hT,hR⟩ := h p hp r B hr hB H
    obtain ⟨Q,hQ,hQ'⟩ := hC L hL r _ hr (by positivity) hT
    refine ⟨Q,hQ,fun x hx => ?_⟩
    have hr0 : 0 < r := by linarith
    apply (norm_sub_le_norm_sub_add_norm_sub _ (at' L fun i => x i) _).trans
    apply (add_le_add (hR x hx) (hQ' x hx)).trans
    have hg : r^4 ≤ r^(d+1) := pow_le_pow_right₀ (by linarith) (by omega)
    apply (add_le_add_left (div_le_div_of_nonneg_left (by positivity : 0 ≤ M*B)
      (by positivity) hg) _).trans
    exact le_of_eq (by ring)

