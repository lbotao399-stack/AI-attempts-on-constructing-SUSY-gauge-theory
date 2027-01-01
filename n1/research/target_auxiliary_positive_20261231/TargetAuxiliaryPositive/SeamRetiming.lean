import TargetReconstruction.Statements.Auxiliary
import Paper.Grassmann
import ReflectedFineHaar
import ActualMidReflection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-!
# Seam retiming and geometry dictionary for `AuxiliaryPositive`

1. Conjugation by the diagonal sign flip `seamSignMat P` at the single temporal slice
   `x 3 = P` moves the antiperiodic seam of `hermitianWilson` from `seam N` (`x 3 = P`)
   to `retimedCut P 3` (`x 3 = P - 1`). Its determinant is `1`, it commutes with all spin
   matrices, and it fixes every past observable `InPast` and its mirror `θ`.
2. Exact pointwise identification between `TargetReconstruction.{mirrorLinks, mirrorGluinoSite,
   PastLink}` and `Step18Aux.Boundary` / `Paper.ActualMidReflection`.
-/

namespace TargetAuxiliaryPositive
open Matrix Complex Paper Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open TargetReconstruction
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ+}

/-! ## 1. Auxiliary operator and weight at an arbitrary cut -/

def auxOperatorAt (cut : Lattice N) (u m : ℝ) (U : GaugeField N) : FieldOp N :=
  (m : ℂ) • 1 + (1 / 2 : ℝ) •
    (1 + onSpin gammaFive * cfc (fun h : ℝ => Real.tanh (u * h / 2)) (hermitianWilson cut U))

def auxWeightAt (cut : Lattice N) (u : ℝ) (U : GaugeField N) : ℝ :=
  Real.exp ((trace (cfc (fun h : ℝ => Real.log (Real.cosh (u * h / 2)))
    (hermitianWilson cut U))).re / 2)

theorem auxOperator_eq_at (u m : ℝ) (U : GaugeField N) :
    auxOperator u m U = auxOperatorAt (seam N) u m U := rfl

theorem auxWeight_eq_at (u : ℝ) (U : GaugeField N) :
    auxWeight u U = auxWeightAt (seam N) u U := rfl

/-! ## 2. Diagonal site sign flip at `x 3 = P` -/

def seamFlip (P : ℕ) (x : Lattice N) : ℂ :=
  if x 3 = (P : ZMod N.val) then -1 else 1

def seamSignMat (P : ℕ) : FieldOp N :=
  Matrix.diagonal fun p : Component N => seamFlip P p.1

lemma seamFlip_mul_self (P : ℕ) (x : Lattice N) :
    seamFlip P x * seamFlip P x = 1 := by
  unfold seamFlip
  split_ifs <;> norm_num

lemma seamFlip_star (P : ℕ) (x : Lattice N) :
    star (seamFlip P x) = seamFlip P x := by
  unfold seamFlip
  split_ifs <;> simp

theorem seamSignMat_sq (P : ℕ) :
    seamSignMat (N := N) P * seamSignMat P = 1 := by
  ext p q
  simp only [seamSignMat, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h : p = q
  · subst h; simp [seamFlip_mul_self]
  · simp [h]

theorem seamSignMat_transpose (P : ℕ) :
    (seamSignMat (N := N) P)ᵀ = seamSignMat P := by
  simp [seamSignMat]

theorem seamSignMat_star (P : ℕ) :
    star (seamSignMat (N := N) P) = seamSignMat P := by
  ext p q
  simp only [Matrix.star_eq_conjTranspose, seamSignMat, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply]
  by_cases h : p = q
  · subst h; simp [seamFlip_star]
  · simp [h, Ne.symm h]

theorem seamSignMat_det (P : ℕ) :
    Matrix.det (seamSignMat (N := N) P) = 1 := by
  rw [seamSignMat, Matrix.det_diagonal, Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro x _
  rw [Fintype.prod_prod_type, Fin.prod_univ_four]
  simp only [Fin.prod_univ_three]
  have hsq := seamFlip_mul_self P x
  calc
    (seamFlip P x * seamFlip P x * seamFlip P x) *
      (seamFlip P x * seamFlip P x * seamFlip P x) *
      (seamFlip P x * seamFlip P x * seamFlip P x) *
      (seamFlip P x * seamFlip P x * seamFlip P x)
        = (seamFlip P x * seamFlip P x) ^ 6 := by ring
    _ = 1 := by rw [hsq, one_pow]

theorem seamSignMat_comm_onSpin (P : ℕ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    seamSignMat (N := N) P * onSpin A = onSpin A * seamSignMat P := by
  ext p q
  simp only [seamSignMat, Matrix.diagonal_mul, Matrix.mul_diagonal, onSpin, Matrix.of_apply]
  by_cases h : p.1 = q.1
  · simp only [h, ↓reduceIte]; ring
  · simp [h]

theorem seamSignMat_conj_hopping (P : ℕ) (_hP : 0 < P) (hN : N.val = 2 * P)
    (U : GaugeField N) (i : Fin 4) :
    seamSignMat P * hopping (seam N) U i * seamSignMat P = hopping (retimedCut P 3) U i := by
  ext ⟨x, s, a⟩ ⟨y, t, b⟩
  simp only [seamSignMat, Matrix.diagonal_mul, Matrix.mul_diagonal, hopping, Matrix.of_apply]
  by_cases hxy : x + unitStep i = y
  · rw [if_pos hxy, if_pos hxy]
    subst hxy
    have hPval : N.val / 2 = P := by omega
    have h1 : (1 : ZMod N.val) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
      omega
    have hflip : seamFlip P x * (if x i = seam N i then (-1 : ℂ) else 1) *
        seamFlip P (x + unitStep i) =
        if x i = retimedCut P 3 i then (-1 : ℂ) else 1 := by
      by_cases hi : i = 3
      · subst hi
        have hstep : (x + unitStep (N := N) 3) 3 = x 3 + 1 := by
          simp [unitStep]
        have hseam : seam N 3 = (P : ZMod N.val) := by
          simp [seam, hPval]
        have hret : retimedCut P 3 3 = (P : ZMod N.val) - 1 := by
          simp [retimedCut]
        rw [hseam, hret]
        unfold seamFlip
        rw [hstep]
        by_cases hxP : x 3 = (P : ZMod N.val)
        · have hx1 : x 3 + 1 ≠ (P : ZMod N.val) := by
            rw [hxP]; intro h; exact h1 (add_left_cancel (h.trans (add_zero _).symm))
          have hxm : x 3 ≠ (P : ZMod N.val) - 1 := by
            rw [hxP]; intro h
            have h' := congrArg (· + 1) h
            rw [sub_add_cancel] at h'
            exact h1 (add_left_cancel (h'.trans (add_zero _).symm))
          simp only [if_pos hxP, if_neg hx1, if_neg hxm]
          norm_num
        · by_cases hxm : x 3 = (P : ZMod N.val) - 1
          · have hx1 : x 3 + 1 = (P : ZMod N.val) := by rw [hxm, sub_add_cancel]
            simp only [if_neg hxP, if_pos hxm, if_pos hx1]
            norm_num
          · have hx1 : x 3 + 1 ≠ (P : ZMod N.val) := by
              intro h
              apply hxm
              have h' := congrArg (· - 1) h
              simpa [add_sub_cancel_right] using h'
            simp only [if_neg hxP, if_neg hxm, if_neg hx1]
            norm_num
      · have hstep : (x + unitStep (N := N) i) 3 = x 3 := by
          simp [unitStep, Pi.single_eq_of_ne (Ne.symm hi)]
        have hseam : seam N i = (P : ZMod N.val) := by simp [seam, hPval]
        have hret : retimedCut P 3 i = (P : ZMod N.val) := by simp [retimedCut, hi]
        rw [hseam, hret]
        have hsq : seamFlip P x * seamFlip P (x + unitStep i) = 1 := by
          unfold seamFlip
          rw [hstep]
          split_ifs <;> norm_num
        calc
          seamFlip P x * (if x i = (P : ZMod N.val) then (-1 : ℂ) else 1) *
            seamFlip P (x + unitStep i)
              = (seamFlip P x * seamFlip P (x + unitStep i)) *
                (if x i = (P : ZMod N.val) then (-1 : ℂ) else 1) := by ring
          _ = if x i = (P : ZMod N.val) then (-1 : ℂ) else 1 := by rw [hsq, one_mul]
    calc
      seamFlip P x *
          ((if x i = seam N i then (-1 : ℂ) else 1) *
            ((1 : Matrix (Fin 4) (Fin 4) ℂ) s t * adjoint (U (x, i)) a b)) *
          seamFlip P (x + unitStep i)
        = (seamFlip P x * (if x i = seam N i then (-1 : ℂ) else 1) *
            seamFlip P (x + unitStep i)) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) s t * adjoint (U (x, i)) a b) := by ring
      _ = _ := by rw [hflip]
  · simp [hxy]

theorem seamSignMat_conj_hopping_star (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    (U : GaugeField N) (i : Fin 4) :
    seamSignMat P * star (hopping (seam N) U i) * seamSignMat P =
      star (hopping (retimedCut P 3) U i) := by
  have h := congrArg star (seamSignMat_conj_hopping P hP hN U i)
  simpa only [star_mul, seamSignMat_star, Matrix.mul_assoc] using h

theorem seamSignMat_conj_wilson (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    (U : GaugeField N) :
    seamSignMat P * wilson (seam N) U * seamSignMat P = wilson (retimedCut P 3) U := by
  have hS : seamSignMat (N := N) P * seamSignMat P = 1 := seamSignMat_sq P
  unfold wilson
  simp only [mul_add, add_mul, mul_neg, neg_mul, mul_one, Finset.mul_sum, Finset.sum_mul,
    hS]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc,
    hS]
  have h1 := seamSignMat_conj_hopping P hP hN U i
  have h2 := seamSignMat_conj_hopping_star P hP hN U i
  have hc : seamSignMat (N := N) P * onSpin (gamma i) = onSpin (gamma i) * seamSignMat P :=
    seamSignMat_comm_onSpin P (gamma i)
  have h3 : seamSignMat P * (onSpin (gamma i) * hopping (seam N) U i) * seamSignMat P =
      onSpin (gamma i) * hopping (retimedCut P 3) U i := by
    calc
      seamSignMat P * (onSpin (gamma i) * hopping (seam N) U i) * seamSignMat P
          = (seamSignMat P * onSpin (gamma i)) * hopping (seam N) U i * seamSignMat P := by
            simp only [Matrix.mul_assoc]
      _ = onSpin (gamma i) * (seamSignMat P * hopping (seam N) U i * seamSignMat P) := by
            rw [hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  have h4 : seamSignMat P * (onSpin (gamma i) * star (hopping (seam N) U i)) * seamSignMat P =
      onSpin (gamma i) * star (hopping (retimedCut P 3) U i) := by
    calc
      seamSignMat P * (onSpin (gamma i) * star (hopping (seam N) U i)) * seamSignMat P
          = (seamSignMat P * onSpin (gamma i)) * star (hopping (seam N) U i) * seamSignMat P := by
            simp only [Matrix.mul_assoc]
      _ = onSpin (gamma i) * (seamSignMat P * star (hopping (seam N) U i) * seamSignMat P) := by
            rw [hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]
  rw [h1, h2, h3, h4]

theorem seamSignMat_conj_hermitianWilson (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    (U : GaugeField N) :
    seamSignMat P * hermitianWilson (seam N) U * seamSignMat P =
      hermitianWilson (retimedCut P 3) U := by
  unfold hermitianWilson
  calc
    seamSignMat P * (onSpin gammaFive * wilson (seam N) U) * seamSignMat P
        = (seamSignMat P * onSpin gammaFive) * wilson (seam N) U * seamSignMat P := by
          simp only [Matrix.mul_assoc]
    _ = onSpin gammaFive * (seamSignMat P * wilson (seam N) U * seamSignMat P) := by
          rw [seamSignMat_comm_onSpin]; simp only [Matrix.mul_assoc]
    _ = onSpin gammaFive * wilson (retimedCut P 3) U := by
          rw [seamSignMat_conj_wilson P hP hN U]

theorem seamSignMat_conj_cfc (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    (U : GaugeField N) {f : ℝ → ℝ} (hf : Continuous f) :
    seamSignMat P * cfc f (hermitianWilson (seam N) U) * seamSignMat P =
      cfc f (hermitianWilson (retimedCut P 3) U) := by
  let uS : unitary (FieldOp N) := ⟨seamSignMat P, by
    rw [Unitary.mem_iff]
    exact ⟨by rw [seamSignMat_star, seamSignMat_sq], by rw [seamSignMat_star, seamSignMat_sq]⟩⟩
  let e : FieldOp N ≃⋆ₐ[ℂ] FieldOp N := Unitary.conjStarAlgAut ℂ (FieldOp N) uS
  have he : ∀ M : FieldOp N, e M = seamSignMat P * M * seamSignMat P := by
    intro M
    change (uS : FieldOp N) * M * star (uS : FieldOp N) = _
    simp [uS, seamSignMat_star]
  have hcont : Continuous e := by
    have : (e : FieldOp N → FieldOp N) = fun M => seamSignMat P * M * seamSignMat P := funext he
    rw [this]; fun_prop
  have hsa : IsSelfAdjoint (hermitianWilson (seam N) U) := by
    rw [← hermitian_is]
    exact (YM.CF.Lat.frame adjointHom U (seam N)).selfadjoint
  have hsa' : IsSelfAdjoint (e (hermitianWilson (seam N) U)) := by
    rw [he, seamSignMat_conj_hermitianWilson P hP hN U, ← hermitian_is]
    exact (YM.CF.Lat.frame adjointHom U (retimedCut P 3)).selfadjoint
  have hmap : e (cfc f (hermitianWilson (seam N) U)) = cfc f (e (hermitianWilson (seam N) U)) :=
    StarAlgHomClass.map_cfc e f (hermitianWilson (seam N) U)
      (hf := hf.continuousOn) (hφ := hcont) (ha := hsa) (hφa := hsa')
  rw [he, he, seamSignMat_conj_hermitianWilson P hP hN U] at hmap
  exact hmap

theorem auxWeight_retimed (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    (u : ℝ) (U : GaugeField N) :
    auxWeight u U = auxWeightAt (retimedCut P 3) u U := by
  have hcont : Continuous fun h : ℝ => Real.log (Real.cosh (u * h / 2)) :=
    (Real.continuous_cosh.comp (by fun_prop)).log fun _ => (Real.cosh_pos _).ne'
  unfold auxWeight auxWeightAt
  apply congrArg Real.exp
  apply congrArg (· / 2)
  apply congrArg Complex.re
  rw [← seamSignMat_conj_cfc P hP hN U hcont, Matrix.trace_mul_cycle, seamSignMat_sq, one_mul]

theorem auxOperator_retimed (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    (u m : ℝ) (U : GaugeField N) :
    seamSignMat P * auxOperator u m U * seamSignMat P =
      auxOperatorAt (retimedCut P 3) u m U := by
  have hcont : Continuous fun h : ℝ => Real.tanh (u * h / 2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (by fun_prop)).div
      (Real.continuous_cosh.comp (by fun_prop)) fun _ => (Real.cosh_pos _).ne'
  unfold auxOperator auxOperatorAt
  have hS := seamSignMat_sq (N := N) P
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hS]
  apply congrArg ((m : ℂ) • (1 : FieldOp N) + ·)
  apply congrArg ((1 / 2 : ℝ) • ·)
  apply congrArg (1 + ·)
  calc
    seamSignMat P * (onSpin gammaFive *
        cfc (fun h : ℝ => Real.tanh (u * h / 2)) (hermitianWilson (seam N) U)) * seamSignMat P
        = (seamSignMat P * onSpin gammaFive) *
            cfc (fun h : ℝ => Real.tanh (u * h / 2)) (hermitianWilson (seam N) U) *
            seamSignMat P := by
          simp only [Matrix.mul_assoc]
    _ = onSpin gammaFive * (seamSignMat P *
            cfc (fun h : ℝ => Real.tanh (u * h / 2)) (hermitianWilson (seam N) U) *
            seamSignMat P) := by
          rw [seamSignMat_comm_onSpin]; simp only [Matrix.mul_assoc]
    _ = onSpin gammaFive *
          cfc (fun h : ℝ => Real.tanh (u * h / 2)) (hermitianWilson (retimedCut P 3) U) := by
          rw [seamSignMat_conj_cfc P hP hN U hcont]

theorem berezin_gaussian_retimed (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    (u m : ℝ) (U : GaugeField N) (F : Grassmann N) (hF : subst (seamSignMat P) F = F) :
    berezin (gaussian (onSpin chargeConj * auxOperator u m U) * F) =
      berezin (gaussian (onSpin chargeConj * auxOperatorAt (retimedCut P 3) u m U) * F) := by
  have hsub := berezin_subst (seamSignMat P)
    (gaussian (onSpin chargeConj * auxOperator u m U) * F)
  rw [seamSignMat_det P, one_mul] at hsub
  change berezinOn (subst (seamSignMat P) (gaussianOn (onSpin chargeConj * auxOperator u m U) * F)) =
    berezinOn (gaussianOn (onSpin chargeConj * auxOperator u m U) * F) at hsub
  rw [map_mul, gaussian_subst, hF, seamSignMat_transpose] at hsub
  have hM : seamSignMat P * (onSpin chargeConj * auxOperator u m U) * seamSignMat P =
      onSpin chargeConj * auxOperatorAt (retimedCut P 3) u m U := by
    calc
      seamSignMat P * (onSpin chargeConj * auxOperator u m U) * seamSignMat P
          = (seamSignMat P * onSpin chargeConj) * auxOperator u m U * seamSignMat P := by
            simp only [Matrix.mul_assoc]
      _ = onSpin chargeConj * (seamSignMat P * auxOperator u m U * seamSignMat P) := by
            rw [seamSignMat_comm_onSpin]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [auxOperator_retimed P hP hN u m U]
  rw [hM] at hsub
  exact hsub.symm

/-! ## 3. Exact geometry dictionary: `TargetReconstruction` ↔ `Step18Aux.Boundary` / `ActualMidReflection` -/

theorem mirrorSite_eq_reflectSite (y : FineSite N) :
    mirrorSite y = reflectSite 3 y := by
  funext i
  by_cases h : i = 3
  · subst h; simp [mirrorSite, reflectSite]
  · simp [mirrorSite, reflectSite, h]

theorem mirrorLinks_eq_reflectGauge (U : GaugeField (N * 2)) :
    mirrorLinks U = reflectGauge 3 U := by
  funext ⟨x, i⟩
  by_cases hi : i = 3
  · subst hi
    simp only [mirrorLinks, reflectGauge, reflectLink, ↓reduceIte, mirrorSite_eq_reflectSite,
      reflectSite_shift_normal]
  · simp only [mirrorLinks, reflectGauge, reflectLink, hi, ↓reduceIte, mirrorSite_eq_reflectSite]

theorem mirrorGluinoSite_eq_midReflect (x : Lattice N) :
    mirrorGluinoSite x = midReflect 3 x := by
  funext i
  by_cases h : i = 3
  · subst h; simp [mirrorGluinoSite, midReflect]; abel
  · simp [mirrorGluinoSite, midReflect, h]

private lemma valMinAbs_lt_zero_iff {n : ℕ} (hn : 0 < n) (z : ZMod n) :
    z.valMinAbs < 0 ↔ n / 2 < z.val := by
  cases n with
  | zero => omega
  | succ m =>
    have hz : z.val < m + 1 := ZMod.val_lt z
    simp only [ZMod.valMinAbs]
    split_ifs with h <;> constructor <;> intro hk <;> omega

private lemma valMinAbs_le_zero_iff {n : ℕ} (hn : 0 < n) (z : ZMod n) :
    z.valMinAbs ≤ 0 ↔ z.val = 0 ∨ n / 2 < z.val := by
  cases n with
  | zero => omega
  | succ m =>
    have hz : z.val < m + 1 := ZMod.val_lt z
    simp only [ZMod.valMinAbs]
    split_ifs with h
    · constructor
      · intro hle; left; omega
      · rintro (h0 | hgt) <;> omega
    · constructor
      · intro _; right; omega
      · intro _; omega

theorem pastLink_iff_allowed_minus (e : FineLink N) :
    PastLink e ↔ Allowed .minus (linkTag 3 e) := by
  have hN : 0 < N.val := N.pos
  have hN2 : 0 < (N * 2 : ℕ+).val := (N * 2 : ℕ+).pos
  have hdiv : (N * 2 : ℕ+).val / 2 = N.val := by
    change N.val * 2 / 2 = N.val
    omega
  have hNeq : (e.1 3 = (N.val : ZMod (N * 2 : ℕ+).val)) ↔ (e.1 3).val = N.val := by
    constructor
    · intro h
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (show N.val < (N * 2 : ℕ+).val by
        change N.val < N.val * 2; omega)]
    · intro h
      apply ZMod.val_injective (N * 2 : ℕ+).val
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (show N.val < (N * 2 : ℕ+).val by
        change N.val < N.val * 2; omega)]
  unfold PastLink Allowed linkTag normalTag tangentTag
  by_cases hi : e.2 = 3
  · simp only [hi, ↓reduceIte, valMinAbs_lt_zero_iff hN2, hdiv, hNeq]
    set k : ℕ := (e.1 3).val
    change (N.val < k ∨ k = N.val) ↔
      (if k < N.val then Slab.plus else Slab.minus) = .boundary ∨
      (if k < N.val then Slab.plus else Slab.minus) = .minus
    by_cases hlt : k < N.val
    · simp only [if_pos hlt]
      constructor
      · intro h; rcases h with h | h <;> omega
      · intro h; rcases h with h | h <;> cases h
    · simp only [if_neg hlt]
      constructor
      · intro _; exact Or.inr trivial
      · intro _; exact (lt_or_eq_of_le (not_lt.mp hlt)).imp id Eq.symm
  · simp only [hi, ↓reduceIte, valMinAbs_le_zero_iff hN2, hdiv, hNeq]
    set k : ℕ := (e.1 3).val
    change ((k = 0 ∨ N.val < k) ∨ k = N.val) ↔
      (if k = 0 ∨ k = N.val then Slab.boundary else if k < N.val then Slab.plus else Slab.minus) = .boundary ∨
      (if k = 0 ∨ k = N.val then Slab.boundary else if k < N.val then Slab.plus else Slab.minus) = .minus
    by_cases h0 : k = 0 ∨ k = N.val
    · simp only [if_pos h0]
      constructor
      · intro _; exact Or.inl trivial
      · intro _
        rcases h0 with h0 | h0
        · exact Or.inl (Or.inl h0)
        · exact Or.inr h0
    · simp only [if_neg h0]
      by_cases hlt : k < N.val
      · simp only [if_pos hlt]
        constructor
        · intro h; rcases h with (h | h) | h <;> omega
        · intro h; rcases h with h | h <;> cases h
      · simp only [if_neg hlt]
        constructor
        · intro _; exact Or.inr trivial
        · intro _
          rcases lt_or_eq_of_le (not_lt.mp hlt) with hlt' | heq'
          · exact Or.inl (Or.inr hlt')
          · exact Or.inr heq'.symm

theorem valMinAbs_neg_site_props (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    (x : Lattice N) (hx : (x 3).valMinAbs < 0) :
    ¬ midPlus P 3 x ∧ x 3 ≠ (P : ZMod N.val) ∧ mirrorGluinoSite x 3 ≠ (P : ZMod N.val) := by
  have hgt : P < (x 3).val := by
    have h1 := (valMinAbs_lt_zero_iff N.pos (x 3)).mp hx
    omega
  have hlt : (x 3).val < N.val := ZMod.val_lt (x 3)
  have hPval : ((P : ZMod N.val)).val = P := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · unfold midPlus; omega
  · intro he
    have hv := congrArg ZMod.val he
    rw [hPval] at hv
    omega
  · intro he
    rw [mirrorGluinoSite_eq_midReflect] at he
    have hv := congrArg ZMod.val he
    rw [show midReflect 3 x 3 = -(x 3) - 1 by simp [midReflect],
      val_mid_reflect (by omega : N.val ≠ 1), hPval] at hv
    omega

theorem subst_seamSignMat_gluino (P : ℕ) (p : Component N)
    (hp : p.1 3 ≠ (P : ZMod N.val)) :
    subst (seamSignMat P) (gluino p) = gluino p := by
  change subst (seamSignMat P) (Paper.gen p) = Paper.gen p
  rw [subst_gen, Finset.sum_eq_single p]
  · simp [seamSignMat, seamFlip, hp]
  · intro q _ hq
    simp [seamSignMat, Ne.symm hq]
  · simp

theorem subst_seamSignMat_of_adjoin (P : ℕ) (F : Grassmann N)
    (hF : F ∈ Algebra.adjoin ℂ
      {g : Grassmann N | ∃ x α a, x 3 ≠ (P : ZMod N.val) ∧ g = gluino (x, α, a)}) :
    subst (seamSignMat P) F = F := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hF
  · rintro g ⟨x, α, a, hx, rfl⟩
    exact subst_seamSignMat_gluino P (x, α, a) hx
  · intro r
    exact AlgHom.commutes _ r
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro a b _ _ ha hb
    rw [map_mul, ha, hb]

theorem subst_seamSignMat_inPast (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {X : GaugeField (N * 2) → Grassmann N} (hX : InPast X) (U : GaugeField (N * 2)) :
    subst (seamSignMat P) (X U) = X U := by
  apply subst_seamSignMat_of_adjoin P
  exact Algebra.adjoin_mono (by
    rintro g ⟨x, α, a, hx, rfl⟩
    exact ⟨x, α, a, (valMinAbs_neg_site_props P hP hN x hx).2.1, rfl⟩) (hX.gluino U)

theorem subst_seamSignMat_mirror_inPast (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {X : GaugeField (N * 2) → Grassmann N} (hX : InPast X) (U : GaugeField (N * 2)) :
    subst (seamSignMat P) (θ (X U)) = θ (X U) := by
  have hmem : θ (X U) ∈ Algebra.adjoin ℂ
      {g : Grassmann N | ∃ x α a, x 3 ≠ (P : ZMod N.val) ∧ g = gluino (x, α, a)} := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ (hX.gluino U)
    · rintro g ⟨x, α, a, hx, rfl⟩
      rw [hθ.gluino]
      refine Subalgebra.sum_mem _ fun β _ => Subalgebra.smul_mem _ ?_ _
      exact Algebra.subset_adjoin ⟨mirrorGluinoSite x, β, a,
        (valMinAbs_neg_site_props P hP hN x hx).2.2, rfl⟩
    · intro r
      rw [Algebra.algebraMap_eq_smul_one, hθ.smul, hθ.one]
      exact Subalgebra.smul_mem _ (one_mem _) _
    · intro a b _ _ ha hb
      rw [hθ.add]
      exact add_mem ha hb
    · intro a b _ _ ha hb
      rw [hθ.mul]
      exact mul_mem hb ha
  exact subst_seamSignMat_of_adjoin P _ hmem

end
end TargetAuxiliaryPositive
