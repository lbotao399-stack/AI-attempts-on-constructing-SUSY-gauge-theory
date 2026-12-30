import Recon.Stmt.Fixed
import Recon.Proof.BoostFamilyAlg
import Recon.Proof.ConeDecay
import Recon.Compose.Kernels

/-! # Boosted wedge points: the exponent, the tube, the bound on the real part

For a real step `d` in the right wedge, the imaginary part of `Λ(s + iθ) d` is `sin θ Λ(s)(d³, d⁰)`, in the closed forward cone. -/

noncomputable section

open scoped ContDiff Topology
open Complex hiding lift
open MeasureTheory Filter Set GoT LatticeGap Recon.Fixed Recon.BoostFam

namespace Recon.WedgeK

variable {n : ℕ}

/-- The point of the average. -/
def bpt (q : ℂ × ℝ) (x : Fin n → E4) : Fin n → Fin 4 → ℂ := lift q.2 (cboost 2 q.1 (re4 x))

theorem lift_eq (ε : ℝ) (z : Fin n → Fin 4 → ℂ) : lift ε z = z + lift ε 0 := by funext j μ; simp [lift]

theorem lift_cont : Continuous fun q : ℝ × (Fin n → Fin 4 → ℂ) => lift q.1 q.2 := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  unfold lift; split_ifs <;> fun_prop

theorem re4_cont : Continuous (re4 : (Fin n → E4) → Fin n → Fin 4 → ℂ) := by unfold re4; fun_prop

theorem bpt_cont : Continuous fun q : (ℂ × ℝ) × (Fin n → E4) => bpt q.1 q.2 :=
  lift_cont.comp (f := fun q : (ℂ × ℝ) × (Fin n → E4) => (q.1.2, cboost 2 q.1.1 (re4 q.2)))
    ((continuous_snd.comp continuous_fst).prodMk ((cboost_cont 2 n).comp
      (f := fun q : (ℂ × ℝ) × (Fin n → E4) => (q.1.1, re4 q.2)) ((continuous_fst.comp continuous_fst).prodMk (re4_cont.comp continuous_snd))))

theorem bpt_diff (x : Fin n → E4) : Differentiable ℂ fun t => bpt (t, 0) x := by
  have : (fun t => bpt (t, 0) x) = fun t => cboost 2 t (re4 x) + lift 0 0 := funext fun t => lift_eq _ _
  rw [this]; exact (cboost_diff 2 _).add_const _

/-! ### The exponent -/

/-- The part of the exponent that is linear in the points. -/
def mL (t : ℂ) : (Fin (n + 1) → E4) →L[ℝ] (Fin n → E4) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun x => phaseLin n (cboost 2 t (re4 x))
    map_add' := fun x y => by
      rw [← map_add]; congr 1; funext j μ
      simp only [cboost, re4, Pi.add_apply, PiLp.add_apply, ofReal_add]; split_ifs <;> ring
    map_smul' := fun c x => by
      have : cboost 2 t (re4 (c • x)) = (c : ℂ) • cboost 2 t (re4 x) := by
        funext j μ
        simp only [cboost, re4, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ofReal_mul]; split_ifs <;> ring
      rw [this, map_smul]; ext p; simp }

theorem mL_apply (t : ℂ) (x : Fin (n + 1) → E4) : mL t x = phaseL (cboost 2 t (re4 x)) := rfl

/-- The part of the damping. -/
def cL (ε : ℝ) : (Fin n → E4) →L[ℝ] ℂ := phaseL (lift ε 0)

theorem phase_bpt (q : ℂ × ℝ) (x : Fin (n + 1) → E4) : phaseL (bpt q x) = mL q.1 x + cL q.2 := by
  rw [bpt, lift_eq]; exact (phaseLin n).map_add _ _

theorem mL_cont : Continuous fun q : ℂ × ℝ => mL (n := n) q.1 := by
  refine continuous_clm_apply.mpr fun x => (phase_diff n).continuous.comp ?_
  exact (cboost_cont 2 (n + 1)).comp (f := fun q : ℂ × ℝ => (q.1, re4 x)) (continuous_fst.prodMk continuous_const)

theorem cL_cont : Continuous fun q : ℂ × ℝ => cL (n := n) q.2 :=
  (phase_diff n).continuous.comp (lift_cont.comp (f := fun q : ℂ × ℝ => (q.2, 0)) (continuous_snd.prodMk continuous_const))

theorem cboost_inv (t : ℂ) (z : Fin n → Fin 4 → ℂ) : cboost 2 t (cboost 2 (-t) z) = z := by
  have h := Complex.cosh_sq_sub_sinh_sq t
  funext j μ
  fin_cases μ <;> simp [cboost, Complex.cosh_neg, Complex.sinh_neg]
  · linear_combination (z j 0) * h
  · linear_combination (z j 3) * h

/-- Only `p = 0` has the exponent zero at all points. -/
theorem mL_inj (t : ℂ) (p : Fin n → E4) (h : ∀ x, mL t x p = 0) : p = 0 := by
  have all (z : Fin (n + 1) → Fin 4 → ℂ) : phase z p = 0 := by
    let w := cboost 2 (-t) z
    let a : Fin (n + 1) → E4 := fun j => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => (w j μ).re
    let b : Fin (n + 1) → E4 := fun j => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => (w j μ).im
    have e : z = cboost 2 t (re4 a) + I • cboost 2 t (re4 b) := by
      rw [← cboost_inv t z]
      funext j μ
      have hw (ν) : w j ν = re4 a j ν + I * re4 b j ν := by
        change w j ν = ((w j ν).re : ℂ) + I * ((w j ν).im : ℂ); rw [mul_comm, re_add_im]
      change cboost 2 t w j μ = _
      simp only [cboost, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw]; split_ifs <;> ring
    have ha : phaseLin n (cboost 2 t (re4 a)) p = 0 := h a
    have hb : phaseLin n (cboost 2 t (re4 b)) p = 0 := h b
    have : phaseLin n z p = 0 := by
      rw [e, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ha, hb]; simp
    exact this
  funext j
  ext μ
  have s := all fun i ν => if j.val < i.val ∧ ν = μ then 1 else 0
  rw [phase_sum, Finset.sum_eq_single j ?_ (by simp)] at s
  · revert s
    refine Fin.cases ?_ (fun k => ?_) μ
    · simp [Fin.succ_ne_zero]
    · intro s
      simpa [Fin.sum_univ_three, (Fin.succ_ne_zero k).symm, ← Finset.mul_sum, ite_and, Fin.succ_inj, Finset.sum_ite_eq'] using s
  · intro i _ ij
    have e : (j.val < i.succ.val) ↔ j.val < i.castSucc.val := by
      have := Fin.val_ne_of_ne ij; simp only [Fin.val_succ, Fin.coe_castSucc]; omega
    simp only [e, sub_self, mul_zero, Finset.sum_const_zero]

/-! ### Imaginary parts -/

/-- The imaginary part of a step. -/
def im (q : ℂ × ℝ) (x : Fin (n + 1) → E4) (j : Fin n) (μ : Fin 4) : ℝ := (bpt q x j.succ μ - bpt q x j.castSucc μ).im

theorem im_cont (j : Fin n) (μ : Fin 4) : Continuous fun q : (ℂ × ℝ) × (Fin (n + 1) → E4) => im q.1 q.2 j μ := by
  have h (i : Fin (n + 1)) : Continuous fun q : (ℂ × ℝ) × (Fin (n + 1) → E4) => bpt q.1 q.2 i μ :=
    (continuous_apply μ).comp ((continuous_apply i).comp bpt_cont)
  exact Complex.continuous_im.comp ((h _).sub (h _))

theorem cosh_im (t : ℂ) : (cosh t).im = Real.sinh t.re * Real.sin t.im := by
  conv_lhs => rw [← re_add_im t, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]

theorem sinh_im (t : ℂ) : (sinh t).im = Real.cosh t.re * Real.sin t.im := by
  conv_lhs => rw [← re_add_im t, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]

theorem im_eq (q : ℂ × ℝ) (x : Fin (n + 1) → E4) (j : Fin n) :
    im q x j 0 = q.2 + Real.sin q.1.im * (Real.sinh q.1.re * (x j.succ - x j.castSucc) 0 + Real.cosh q.1.re * (x j.succ - x j.castSucc) 3) ∧
    im q x j 1 = 0 ∧ im q x j 2 = 0 ∧
    im q x j 3 = Real.sin q.1.im * (Real.cosh q.1.re * (x j.succ - x j.castSucc) 0 + Real.sinh q.1.re * (x j.succ - x j.castSucc) 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [im, bpt, lift, cboost, re4, cosh_im, sinh_im] <;> ring

/-- Steps of the points of wedge ordered supports. -/
def Right (x : Fin (n + 1) → E4) : Prop := ∀ j : Fin n, |(x j.succ - x j.castSucc) 0| < (x j.succ - x j.castSucc) 3

theorem im_pos {q : ℂ × ℝ} (h0 : 0 ≤ Real.sin q.1.im) {x : Fin (n + 1) → E4} (hx : Right x) (j : Fin n) :
    |im q x j 3| + q.2 ≤ im q x j 0 ∧ (0 < Real.sin q.1.im → |im q x j 3| + q.2 < im q x j 0) := by
  obtain ⟨e0, -, -, e3⟩ := im_eq q x j
  obtain ⟨h1, h2⟩ := abs_lt.mp (hx j)
  set a := (x j.succ - x j.castSucc) 0
  set b := (x j.succ - x j.castSucc) 3
  have p := Real.exp_pos q.1.re
  have m := Real.exp_pos (-q.1.re)
  rw [← Real.cosh_add_sinh] at p
  rw [← Real.cosh_sub_sinh] at m
  have A : 0 < (Real.cosh q.1.re + Real.sinh q.1.re) * (b + a) := mul_pos p (by linarith)
  have B : 0 < (Real.cosh q.1.re - Real.sinh q.1.re) * (b - a) := mul_pos m (by linarith)
  constructor
  · rw [← le_sub_iff_add_le, abs_le, e0, e3]
    constructor <;> nlinarith [mul_nonneg h0 A.le, mul_nonneg h0 B.le]
  · intro h
    rw [← lt_sub_iff_add_lt, abs_lt, e0, e3]
    constructor <;> nlinarith [mul_pos h A, mul_pos h B]

/-- In the open strip, or with damping, the points are in the tube. -/
theorem bpt_mem {q : ℂ × ℝ} (h1 : q.1 ∈ cl) (h2 : 0 ≤ q.2) (h : q.1 ∈ op ∨ 0 < q.2) {x : Fin (n + 1) → E4}
    (hx : Right x) : bpt q x ∈ tube (n + 1) := by
  intro i j ij
  obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin n, i = k.castSucc ∧ j = k.succ :=
    ⟨⟨i.val, by have := j.2; omega⟩, Fin.ext rfl, Fin.ext ij.symm⟩
  obtain ⟨a, b⟩ := im_pos (Real.sin_nonneg_of_mem_Icc h1) hx k
  obtain ⟨-, e1, e2, -⟩ := im_eq q x k
  have s : |im q x k 3| < im q x k 0 := by
    rcases h with h | h
    · have := b (Real.sin_pos_of_mem_Ioo h); linarith
    · linarith
  refine ⟨(abs_nonneg _).trans_lt s, ?_⟩
  change ∑ s : Fin 3, im q x k s.succ ^ 2 < im q x k 0 ^ 2
  rw [Fin.sum_univ_three]
  change im q x k 1 ^ 2 + im q x k 2 ^ 2 + im q x k 3 ^ 2 < _
  rw [e1, e2, ← sq_abs (im q x k 3)]
  nlinarith [abs_nonneg (im q x k 3)]

/-- The bound on the real part of the exponent, up to the edges. -/
theorem re_le {C : ℝ} {q : ℂ × ℝ} (h1 : q.1 ∈ cl) (h2 : 0 ≤ q.2) {x : Fin (n + 1) → E4} (hx : Right x) (p : Fin n → E4)
    (hp : ∀ j, √(spaceSq (p j)) ≤ p j 0 + C) : (phase (bpt q x) p).re ≤ ∑ j, |C| * im q x j 0 := by
  rw [← neg_le_neg_iff, phase_re, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨-, e1, e2, -⟩ := im_eq q x j
  have a := (im_pos (Real.sin_nonneg_of_mem_Icc h1) hx j).1
  change _ ≤ p j 0 * im q x j 0 - ∑ s : Fin 3, p j s.succ * im q x j s.succ
  rw [Fin.sum_univ_three]
  change _ ≤ p j 0 * im q x j 0 - (p j 1 * im q x j 1 + p j 2 * im q x j 2 + p j 3 * im q x j 3)
  rw [e1, e2]
  have b : |p j 3| ≤ p j 0 + |C| := by
    refine le_trans ?_ ((hp j).trans (add_le_add_left (le_abs_self C) _))
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun s : Fin 3 => p j s.succ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)
  have y0 : |im q x j 3| ≤ im q x j 0 := by linarith
  have c : p j 3 * im q x j 3 ≤ |p j 3| * im q x j 0 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left y0 (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right b ((abs_nonneg _).trans y0)]

end Recon.WedgeK
