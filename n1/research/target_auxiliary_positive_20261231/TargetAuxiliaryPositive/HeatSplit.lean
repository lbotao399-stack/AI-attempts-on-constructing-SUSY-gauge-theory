import TargetAuxiliaryPositive.HeatSplitCore

/-!
# Clause `(L3) HeatSplit` of `Statements/AuxiliarySplit.lean`

Proves `heatSplit_proved : TargetReconstruction.Step05.HeatSplit` from the
spin, mirror-derivative, half-space, and crossing-bond lemmas in `HeatSplitCore`.
-/

namespace TargetAuxiliaryPositive
open Matrix Complex Paper Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open TargetReconstruction TargetReconstruction.Step05
open scoped BigOperators ComplexConjugate

noncomputable section

section LatticeWilsonSplit

variable {N : ℕ+}

def restrictMat (Psite Qsite : Lattice N → Prop) [DecidablePred Psite] [DecidablePred Qsite]
    (M : FieldOp N) : FieldOp N :=
  Matrix.of fun p q => if Psite p.1 ∧ Qsite q.1 then M p q else 0

lemma restrictMat_supportedOn (Psite Qsite : Lattice N → Prop)
    [DecidablePred Psite] [DecidablePred Qsite] (M : FieldOp N) :
    SupportedOn Psite (restrictMat Psite Psite M) := by
  intro p q hne
  by_contra h
  apply hne
  simp [restrictMat, h]

lemma restrictMat_split (M : FieldOp N) :
    M = restrictMat isHalfSite isHalfSite M +
        restrictMat (fun z => ¬ isHalfSite z) (fun z => ¬ isHalfSite z) M +
        (restrictMat (fun z => ¬ isHalfSite z) isHalfSite M +
         restrictMat isHalfSite (fun z => ¬ isHalfSite z) M) := by
  ext p q
  by_cases hp : isHalfSite p.1 <;> by_cases hq : isHalfSite q.1 <;>
    simp [restrictMat, hp, hq]

lemma restrictMat_skew (S : Lattice N → Prop) [DecidablePred S] (M : FieldOp N)
    (hCM : (onSpin (N := N) chargeConj * M)ᵀ = -(onSpin (N := N) chargeConj * M)) :
    (onSpin (N := N) chargeConj * restrictMat S S M)ᵀ =
      -(onSpin (N := N) chargeConj * restrictMat S S M) := by
  ext ⟨x, s, a⟩ ⟨y, t, b⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, spin_mul_read, restrictMat, Matrix.of_apply]
  by_cases h : S x ∧ S y
  · have h' : S y ∧ S x := ⟨h.2, h.1⟩
    simp only [if_pos h, if_pos h']
    have he := congrFun (congrFun hCM (x, s, a)) (y, t, b)
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, spin_mul_read] using he
  · have h' : ¬ (S y ∧ S x) := fun hxy => h ⟨hxy.2, hxy.1⟩
    simp [h, h']

lemma restrictMat_star_eq (S : Lattice N → Prop) [DecidablePred S] (M : FieldOp N) :
    star (restrictMat S S M) = restrictMat S S (star M) := by
  ext p q
  simp only [Matrix.star_apply, restrictMat, Matrix.of_apply]
  by_cases h : S p.1 ∧ S q.1
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h]
  · have h' : ¬ (S q.1 ∧ S p.1) := fun hqp => h ⟨hqp.2, hqp.1⟩
    rw [if_neg h', if_neg h, star_zero]

lemma wilson_entry (cut : Lattice N) (V : GaugeField N) (x y : Lattice N)
    (s t : Fin 4) (a b : Fin 3) :
    wilson cut V (x, s, a) (y, t, b) =
      (3 : ℂ) * (1 : FieldOp N) (x, s, a) (y, t, b) -
      ∑ i : Fin 4,
        ((if x + unitStep i = y then edgeSign cut i x * minusProj i s t * adjoint (V (x, i)) a b else 0) +
         (if y + unitStep i = x then edgeSign cut i y * plusProj i s t * adjoint (V (y, i)) b a else 0)) := by
  have hW : wilson cut V = (3 : ℂ) • (1 : FieldOp N) -
      ∑ i : Fin 4, (onSpin (N := N) (minusProj i) * hopping cut V i +
        onSpin (N := N) (plusProj i) * star (hopping cut V i)) := by
    have h1 := H_split cut V
    unfold hermitianWilson at h1
    have h2 := congrArg (onSpin (N := N) gammaFive * ·) h1
    simp only [← Matrix.mul_assoc, spin_mul, five_sq, spin_one, Matrix.one_mul] at h2
    rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h3 : (-1 + 4 • (1 : FieldOp N)) = (3 : ℂ) • (1 : FieldOp N) := by
      have h4 : (4 : ℕ) • (1 : FieldOp N) = (4 : ℂ) • (1 : FieldOp N) := by
        rw [← Nat.cast_smul_eq_nsmul ℂ]; rfl
      rw [h4, show (-1 : FieldOp N) = (-1 : ℂ) • (1 : FieldOp N) by simp, ← add_smul]
      norm_num
    rw [← add_sub_assoc, h3]
  rw [hW, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.add_apply, spin_forward_entry, spin_backward_entry]

lemma gammaFive_movedWilson_eq_retimed (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    (V : GaugeField N) :
    onSpin (N := N) gammaFive * movedWilson V = wilson (retimedCut P 3) V := by
  have hR : rowSign N = seamSignMat P := by
    rw [rowSign_eq_seamSignMat, show N.val / 2 = P by omega]
  unfold movedWilson hermitianWilson
  rw [hR]
  calc
    onSpin (N := N) gammaFive *
        (seamSignMat P * (onSpin (N := N) gammaFive * wilson (seam N) V) * seamSignMat P)
        = (onSpin (N := N) gammaFive * seamSignMat P) * onSpin (N := N) gammaFive *
            wilson (seam N) V * seamSignMat P := by
          simp only [Matrix.mul_assoc]
    _ = seamSignMat P * (onSpin (N := N) gammaFive * onSpin (N := N) gammaFive) *
            wilson (seam N) V * seamSignMat P := by
          rw [← seamSignMat_comm_onSpin]; simp only [Matrix.mul_assoc]
    _ = seamSignMat P * wilson (seam N) V * seamSignMat P := by
          rw [spin_mul, five_sq, spin_one, Matrix.mul_one]
    _ = wilson (retimedCut P 3) V := seamSignMat_conj_wilson P hP hN V

lemma charge_star_wilson_skew (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P) (V : GaugeField N) :
    (onSpin (N := N) chargeConj * star (wilson (retimedCut P 3) V))ᵀ =
      -(onSpin (N := N) chargeConj * star (wilson (retimedCut P 3) V)) := by
  let W : FieldOp N := wilson (retimedCut P 3) V
  have hH : star (onSpin (N := N) gammaFive * W) = onSpin (N := N) gammaFive * W := by
    dsimp only [W]
    rw [← gammaFive_movedWilson_eq_retimed P hP hN V]
    have h1 := (symmetries_proved N V).1
    have hfive : onSpin (N := N) gammaFive * onSpin (N := N) gammaFive = 1 := by
      rw [spin_mul, five_sq, spin_one]
    have hR_st : star (rowSign N) = rowSign N := by
      rw [rowSign_eq_seamSignMat]; exact seamSignMat_star _
    unfold movedWilson
    rw [← Matrix.mul_assoc, hfive, Matrix.one_mul, star_mul, star_mul, hR_st, h1, Matrix.mul_assoc]
  have hG5_st : star (onSpin (N := N) gammaFive) = onSpin (N := N) gammaFive := five_hermitian
  have hG5_tr : (onSpin (N := N) gammaFive)ᵀ = onSpin (N := N) gammaFive := by
    rw [spin_transpose, five_transpose]
  have hG5_sq : onSpin (N := N) gammaFive * onSpin (N := N) gammaFive = 1 := by
    rw [spin_mul, five_sq, spin_one]
  have hCG5 : onSpin (N := N) chargeConj * onSpin (N := N) gammaFive =
      onSpin (N := N) gammaFive * onSpin (N := N) chargeConj := by
    rw [spin_mul, spin_mul, charge_gammaFive_comm]
  have hstarW : star W = onSpin (N := N) gammaFive * W * onSpin (N := N) gammaFive := by
    rw [star_mul, hG5_st] at hH
    have h1 := congrArg (· * onSpin (N := N) gammaFive) hH
    simpa only [Matrix.mul_assoc, hG5_sq, Matrix.mul_one] using h1
  have hCW : (onSpin (N := N) chargeConj * W)ᵀ = -(onSpin (N := N) chargeConj * W) := by
    dsimp only [W]
    rw [← gammaFive_movedWilson_eq_retimed P hP hN V]
    exact (symmetries_proved N V).2
  have hC_tr : (onSpin (N := N) chargeConj)ᵀ = -onSpin (N := N) chargeConj := by
    rw [spin_transpose, charge_skew, spin_neg]
  have hWT_C : Wᵀ * onSpin (N := N) chargeConj = onSpin (N := N) chargeConj * W := by
    rw [Matrix.transpose_mul, hC_tr, Matrix.mul_neg, neg_inj] at hCW
    exact hCW
  rw [hstarW]
  calc
    (onSpin (N := N) chargeConj * (onSpin (N := N) gammaFive * W * onSpin (N := N) gammaFive))ᵀ
        = onSpin (N := N) gammaFive * (Wᵀ * (onSpin (N := N) gammaFive * (-onSpin (N := N) chargeConj))) := by
          simp only [Matrix.transpose_mul, hG5_tr, hC_tr, Matrix.mul_assoc]
    _ = -(onSpin (N := N) gammaFive * (Wᵀ * onSpin (N := N) chargeConj) * onSpin (N := N) gammaFive) := by
          rw [Matrix.mul_neg, ← hCG5]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -(onSpin (N := N) gammaFive * (onSpin (N := N) chargeConj * W) * onSpin (N := N) gammaFive) := by
          rw [hWT_C]
    _ = -(onSpin (N := N) chargeConj * (onSpin (N := N) gammaFive * W * onSpin (N := N) gammaFive)) := by
          rw [← Matrix.mul_assoc, ← hCG5]; simp only [Matrix.mul_assoc]

lemma pastLink_of_half_spatial (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {y : Lattice N} (hy : isHalfSite y) {i : Fin 4} (hi : i ≠ 3) :
    PastLink (fineSite y, i) ∧ PastLink (fineSite y + unitStep (N := N * 2) i, i) := by
  have hyP : P ≤ (y 3).val := (isHalfSite_iff_ge P hP hN y).mp hy
  have hval : (fineSite y 3).val = 2 * (y 3).val + 1 := fineSite_val y 3
  have hshift : ((fineSite y + unitStep (N := N * 2) i) 3).val = 2 * (y 3).val + 1 := by
    rw [show (fineSite y + unitStep (N := N * 2) i) 3 = fineSite y 3 by
      rw [Pi.add_apply, show unitStep (N := N * 2) i 3 = 0 by
        unfold unitStep; exact Pi.single_eq_of_ne (Ne.symm hi) _, add_zero], hval]
  constructor <;> rw [pastLink_iff_allowed_minus]
  · refine Or.inr ?_
    unfold linkTag tangentTag normalTag
    rw [if_neg hi, hval]
    have h1 : 2 * (y 3).val + 1 ≠ N.val := by omega
    have hlt : ¬ 2 * (y 3).val + 1 < N.val := by omega
    simp [h1, hlt]
  · refine Or.inr ?_
    unfold linkTag tangentTag normalTag
    rw [if_neg hi, hshift]
    have h1 : 2 * (y 3).val + 1 ≠ N.val := by omega
    have hlt : ¬ 2 * (y 3).val + 1 < N.val := by omega
    simp [h1, hlt]

lemma pastLink_of_half_temporal (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {y : Lattice N} (hy : isHalfSite y) (hy1 : isHalfSite (y + unitStep (N := N) 3)) :
    PastLink (fineSite y, 3) ∧ PastLink (fineSite y + unitStep (N := N * 2) 3, 3) := by
  have hyP : P ≤ (y 3).val := (isHalfSite_iff_ge P hP hN y).mp hy
  have hy1P : P ≤ ((y + unitStep (N := N) 3) 3).val := (isHalfSite_iff_ge P hP hN _).mp hy1
  have hylt : (y 3).val < N.val := ZMod.val_lt (y 3)
  have hstep : ((y + unitStep (N := N) 3) 3).val = ((y 3).val + 1) % N.val := by
    rw [Pi.add_apply, show unitStep (N := N) 3 3 = 1 by simp [unitStep],
      ZMod.val_add, ZMod.val_one'' (by omega)]
  have hnotwrap : (y 3).val + 1 < N.val := by
    by_contra h
    have heq : (y 3).val + 1 = N.val := by omega
    rw [heq, Nat.mod_self] at hstep
    omega
  have hval : (fineSite y 3).val = 2 * (y 3).val + 1 := fineSite_val y 3
  have hval2 : ((fineSite y + unitStep (N := N * 2) 3) 3).val = 2 * (y 3).val + 2 := by
    rw [val_shift_normal (N := N), hval, Nat.mod_eq_of_lt (by omega)]
  constructor <;> rw [pastLink_iff_allowed_minus]
  · refine Or.inr ?_
    rw [linkTag_normal (N := N), hval]
    have hlt : ¬ 2 * (y 3).val + 1 < N.val := by omega
    simp [normalTag, hlt]
  · refine Or.inr ?_
    rw [linkTag_normal (N := N), hval2]
    have hlt : ¬ 2 * (y 3).val + 2 < N.val := by omega
    simp [normalTag, hlt]

lemma fermionLinks_eq_of_past {U V : GaugeField (N * 2)} (y : Lattice N) (i : Fin 4)
    (h1 : U (fineSite y, i) = V (fineSite y, i))
    (h2 : U (fineSite y + unitStep (N := N * 2) i, i) = V (fineSite y + unitStep (N := N * 2) i, i)) :
    fermionLinks U (y, i) = fermionLinks V (y, i) := by
  unfold fermionLinks; rw [h1, h2]

lemma fermionLinks_half_local (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {k : ℕ} {U : Fin k → Fin k → GaugeField (N * 2)} {x : Fin k → GaugeField (N * 2)}
    (hG : Glued U x) (i j : Fin k) (y : Lattice N) (μ : Fin 4)
    (hy : isHalfSite y) (hy1 : isHalfSite (y + unitStep (N := N) μ)) :
    fermionLinks (U i j) (y, μ) = fermionLinks (x j) (y, μ) := by
  by_cases hμ : μ = 3
  · subst hμ
    have hp := pastLink_of_half_temporal P hP hN hy hy1
    exact fermionLinks_eq_of_past y 3 (hG i j _ hp.1).1 (hG i j _ hp.2).1
  · have hp := pastLink_of_half_spatial P hP hN hy hμ
    exact fermionLinks_eq_of_past y μ (hG i j _ hp.1).1 (hG i j _ hp.2).1

/-- **Identity 1**: the `H⁻ × H⁻` block of `wilson (retimedCut P 3) (fermionLinks (U i j))`
depends only on `x j`. -/
lemma wilson_mm_local (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {k : ℕ} {U : Fin k → Fin k → GaugeField (N * 2)} {x : Fin k → GaugeField (N * 2)}
    (hG : Glued U x) (i j : Fin k) :
    restrictMat isHalfSite isHalfSite (wilson (retimedCut P 3) (fermionLinks (U i j))) =
      restrictMat isHalfSite isHalfSite (wilson (retimedCut P 3) (fermionLinks (x j))) := by
  ext ⟨y₁, s, a⟩ ⟨y₂, t, b⟩
  simp only [restrictMat, Matrix.of_apply]
  by_cases h : isHalfSite y₁ ∧ isHalfSite y₂
  · rw [if_pos h, if_pos h, wilson_entry, wilson_entry]
    refine congrArg ((3 : ℂ) * (1 : FieldOp N) (y₁, s, a) (y₂, t, b) - ·) ?_
    apply Finset.sum_congr rfl; intro μ _
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hstep : y₁ + unitStep (N := N) μ = y₂
      · rw [if_pos hstep, if_pos hstep]
        have hy2 : isHalfSite (y₁ + unitStep (N := N) μ) := by rw [hstep]; exact h.2
        rw [fermionLinks_half_local P hP hN hG i j y₁ μ h.1 hy2]
      · rw [if_neg hstep, if_neg hstep]
    · by_cases hstep : y₂ + unitStep (N := N) μ = y₁
      · rw [if_pos hstep, if_pos hstep]
        have hy1 : isHalfSite (y₂ + unitStep (N := N) μ) := by rw [hstep]; exact h.1
        rw [fermionLinks_half_local P hP hN hG i j y₂ μ h.2 hy1]
      · rw [if_neg hstep, if_neg hstep]
  · rw [if_neg h, if_neg h]

/-- **Identity 2**: the `H⁺ × H⁺` block of `wilson (retimedCut P 3) (fermionLinks (U i j))`
is the mirror-conjugate of the `H⁻ × H⁻` block for `x i`. -/
lemma wilson_pp_mirror (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {k : ℕ} {U : Fin k → Fin k → GaugeField (N * 2)} {x : Fin k → GaugeField (N * 2)}
    (hG : Glued U x) (i j : Fin k) :
    restrictMat (fun z => ¬ isHalfSite z) (fun z => ¬ isHalfSite z)
        (wilson (retimedCut P 3) (fermionLinks (U i j))) =
      mirrorMat N *
        (restrictMat isHalfSite isHalfSite
          (wilson (retimedCut P 3) (fermionLinks (x i)))).map star *
        mirrorMat N := by
  have hN1 : N.val ≠ 1 := by omega
  ext ⟨z₁, s, a⟩ ⟨z₂, t, b⟩
  let y₁ := mirrorGluinoSite z₁
  let y₂ := mirrorGluinoSite z₂
  have hRHS : (mirrorMat N *
      (restrictMat isHalfSite isHalfSite
        (wilson (retimedCut P 3) (fermionLinks (x i)))).map star *
      mirrorMat N) (z₁, s, a) (z₂, t, b) =
      if isHalfSite y₁ ∧ isHalfSite y₂ then
        ∑ α : Fin 4, ∑ β : Fin 4,
          mirrorSpin s α * star (wilson (retimedCut P 3) (fermionLinks (x i)) (y₁, α, a) (y₂, β, b)) *
            mirrorSpin β t
      else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y₂]
    · rw [Fintype.sum_prod_type]
      have h1 : ∀ β : Fin 4,
          (∑ b' : Fin 3,
            (mirrorMat N * (restrictMat isHalfSite isHalfSite
              (wilson (retimedCut P 3) (fermionLinks (x i)))).map star) (z₁, s, a) (y₂, β, b') *
            mirrorMat N (y₂, β, b') (z₂, t, b)) =
          (mirrorMat N * (restrictMat isHalfSite isHalfSite
            (wilson (retimedCut P 3) (fermionLinks (x i)))).map star) (z₁, s, a) (y₂, β, b) *
          mirrorSpin β t := by
        intro β
        rw [Finset.sum_eq_single b]
        · have ht : mirrorSpin t β = mirrorSpin β t := by
            have := congrFun (congrFun mirrorSpin_transpose β) t; simpa using this
          simp only [mirrorMat, Matrix.of_apply, y₂, mirrorGluinoSite_involutive, and_self,
            ↓reduceIte, ht]
        · intro b' _ hb'; simp [mirrorMat, Ne.symm hb']
        · simp
      simp_rw [h1]
      have h2 : ∀ β : Fin 4,
          (mirrorMat N * (restrictMat isHalfSite isHalfSite
            (wilson (retimedCut P 3) (fermionLinks (x i)))).map star) (z₁, s, a) (y₂, β, b) =
          if isHalfSite y₁ ∧ isHalfSite y₂ then
            ∑ α : Fin 4, mirrorSpin s α *
              star (wilson (retimedCut P 3) (fermionLinks (x i)) (y₁, α, a) (y₂, β, b))
          else 0 := by
        intro β
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y₁]
        · rw [Fintype.sum_prod_type]
          have h3 : ∀ α : Fin 4,
              (∑ a' : Fin 3, mirrorMat N (z₁, s, a) (y₁, α, a') *
                ((restrictMat isHalfSite isHalfSite
                  (wilson (retimedCut P 3) (fermionLinks (x i)))).map star) (y₁, α, a') (y₂, β, b)) =
              if isHalfSite y₁ ∧ isHalfSite y₂ then
                mirrorSpin s α *
                  star (wilson (retimedCut P 3) (fermionLinks (x i)) (y₁, α, a) (y₂, β, b))
              else 0 := by
            intro α
            rw [Finset.sum_eq_single a]
            · have ht : mirrorSpin α s = mirrorSpin s α := by
                have := congrFun (congrFun mirrorSpin_transpose s) α; simpa using this
              simp only [mirrorMat, restrictMat, Matrix.map_apply, Matrix.of_apply, y₁, and_self,
                ↓reduceIte, ht]
              split_ifs <;> simp
            · intro a' _ ha'; simp [mirrorMat, ha']
            · simp
          simp_rw [h3]
          by_cases hy : isHalfSite y₁ ∧ isHalfSite y₂ <;> simp [hy]
        · intro w _ hw
          apply Finset.sum_eq_zero; intro ⟨α, a'⟩ _; simp [mirrorMat, y₁, hw]
        · simp
      simp_rw [h2]
      by_cases hy : isHalfSite y₁ ∧ isHalfSite y₂
      · simp only [if_pos hy, Finset.sum_mul]
        exact Finset.sum_comm
      · simp [hy]
    · intro w _ hw
      apply Finset.sum_eq_zero; intro ⟨β, b'⟩ _
      have hw' : z₂ ≠ mirrorGluinoSite w := fun h =>
        hw (by rw [show y₂ = mirrorGluinoSite z₂ from rfl, h, mirrorGluinoSite_involutive])
      simp [mirrorMat, hw']
    · simp
  rw [hRHS]
  simp only [restrictMat, Matrix.of_apply]
  have hyiff : (isHalfSite y₁ ∧ isHalfSite y₂) ↔ (¬ isHalfSite z₁ ∧ ¬ isHalfSite z₂) := by
    rw [isHalfSite_mirror_iff P hP hN, isHalfSite_mirror_iff P hP hN]
  by_cases hz : ¬ isHalfSite z₁ ∧ ¬ isHalfSite z₂
  · have hy : isHalfSite y₁ ∧ isHalfSite y₂ := hyiff.mpr hz
    rw [if_pos hz, if_pos hy, wilson_entry]
    simp_rw [wilson_entry, star_sub, star_mul, star_sum, star_add]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · have hz_eq : z₁ = z₂ ↔ y₁ = y₂ := by
        constructor
        · intro h; simp [y₁, y₂, h]
        · intro h; have := congrArg mirrorGluinoSite h
          simpa [y₁, y₂, mirrorGluinoSite_involutive] using this
      by_cases h12 : z₁ = z₂
      · by_cases hab : a = b
        · subst h12; subst hab
          have hsq : ∑ α : Fin 4, ∑ β : Fin 4,
              mirrorSpin s α * (star ((1 : FieldOp N) (y₁, α, a) (y₁, β, a)) * star (3 : ℂ)) *
                mirrorSpin β t =
              (3 : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) s t := by
            have hinner : ∀ α : Fin 4,
                (∑ β : Fin 4, mirrorSpin s α *
                  (star ((1 : FieldOp N) (y₁, α, a) (y₁, β, a)) * star (3 : ℂ)) *
                  mirrorSpin β t) =
                (3 : ℂ) * (mirrorSpin s α * mirrorSpin α t) := by
              intro α
              rw [Finset.sum_eq_single α]
              · simp; ring
              · intro β _ hβα; simp [Ne.symm hβα]
              · simp
            simp_rw [hinner, ← Finset.mul_sum]
            have hm := congrFun (congrFun mirrorSpin_sq s) t
            simpa [Matrix.mul_apply] using congrArg ((3 : ℂ) * ·) hm
          rw [hsq]
          by_cases hst : s = t <;> simp [Matrix.one_apply, hst]
        · have h0 : ∀ α β : Fin 4, (1 : FieldOp N) (y₁, α, a) (y₂, β, b) = 0 := fun α β => by
            simp [hab]
          simp [hab, h0]
      · have hy12 : y₁ ≠ y₂ := mt hz_eq.mpr h12
        have h0 : ∀ α β : Fin 4, (1 : FieldOp N) (y₁, α, a) (y₂, β, b) = 0 := fun α β => by
          simp [hy12]
        simp [h12, h0]
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      have hswap : (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
          mirrorSpin s α *
            (star (if y₁ + unitStep μ = y₂ then
                edgeSign (retimedCut P 3) μ y₁ * minusProj μ α β * adjoint (fermionLinks (x i) (y₁, μ)) a b
              else 0) +
             star (if y₂ + unitStep μ = y₁ then
                edgeSign (retimedCut P 3) μ y₂ * plusProj μ α β * adjoint (fermionLinks (x i) (y₂, μ)) b a
              else 0)) * mirrorSpin β t) =
          ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          mirrorSpin s α *
            (star (if y₁ + unitStep μ = y₂ then
                edgeSign (retimedCut P 3) μ y₁ * minusProj μ α β * adjoint (fermionLinks (x i) (y₁, μ)) a b
              else 0) +
             star (if y₂ + unitStep μ = y₁ then
                edgeSign (retimedCut P 3) μ y₂ * plusProj μ α β * adjoint (fermionLinks (x i) (y₂, μ)) b a
              else 0)) * mirrorSpin β t := by
        calc
          _ = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, _ := Finset.sum_comm
      rw [hswap]
      apply Finset.sum_congr rfl; intro μ _
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      have hedge_real : ∀ (z : Lattice N), star (edgeSign (retimedCut P 3) μ z) =
          edgeSign (retimedCut P 3) μ z := fun z => by
        unfold edgeSign; split_ifs <;> simp
      by_cases hμ : μ = 3
      · subst hμ
        conv_rhs => rw [add_comm]
        have hf_iff : z₁ + unitStep 3 = z₂ ↔ y₂ + unitStep 3 = y₁ := by
          have h1 : mirrorGluinoSite (z₁ + unitStep 3) = y₁ - unitStep 3 := by
            rw [mirrorGluinoSite_eq_midReflect, midReflect_shift_norm, ← mirrorGluinoSite_eq_midReflect]
          constructor
          · intro h
            have h2 : y₂ = y₁ - unitStep 3 := by rw [← h1, h]
            rw [h2, sub_add_cancel]
          · intro h
            have h2 : mirrorGluinoSite (z₁ + unitStep 3) = mirrorGluinoSite z₂ := by
              rw [h1, ← h, add_sub_cancel_right]
            have h3 := congrArg mirrorGluinoSite h2
            simpa only [mirrorGluinoSite_involutive] using h3
        have hb_iff : z₂ + unitStep 3 = z₁ ↔ y₁ + unitStep 3 = y₂ := by
          have h1 : mirrorGluinoSite (z₂ + unitStep 3) = y₂ - unitStep 3 := by
            rw [mirrorGluinoSite_eq_midReflect, midReflect_shift_norm, ← mirrorGluinoSite_eq_midReflect]
          constructor
          · intro h
            have h2 : y₁ = y₂ - unitStep 3 := by rw [← h1, h]
            rw [h2, sub_add_cancel]
          · intro h
            have h2 : mirrorGluinoSite (z₂ + unitStep 3) = mirrorGluinoSite z₁ := by
              rw [h1, ← h, add_sub_cancel_right]
            have h3 := congrArg mirrorGluinoSite h2
            simpa only [mirrorGluinoSite_involutive] using h3
        congr 1
        · by_cases hst : z₁ + unitStep 3 = z₂
          · have hst' : y₂ + unitStep 3 = y₁ := hf_iff.mp hst
            rw [if_pos hst]
            simp only [if_pos hst', star_mul, hedge_real, adjoint_real]
            have hsign : edgeSign (retimedCut P 3) 3 y₂ = edgeSign (retimedCut P 3) 3 z₁ := by
              have h1 := retimed_normal_sign P hN 3 z₁
              rwa [hst, ← mirrorGluinoSite_eq_midReflect] at h1
            have hcol : adjoint (fermionLinks (x i) (y₂, 3)) b a =
                adjoint (fermionLinks (U i j) (z₁, 3)) a b := by
              have hp := pastLink_of_half_temporal P hP hN hy.2 (hst'.symm ▸ hy.1)
              have hfl : fermionLinks (x i) (y₂, 3) = fermionLinks (mirrorLinks (U i j)) (y₂, 3) :=
                (fermionLinks_eq_of_past y₂ 3 (hG i j _ hp.1).2 (hG i j _ hp.2).2).symm
              rw [hfl, mirrorLinks_eq_reflectGauge, fermion_reflect_normal hN1 3 y₂ (U i j),
                ← mirrorGluinoSite_eq_midReflect, show mirrorGluinoSite y₂ = z₂ from
                  mirrorGluinoSite_involutive z₂,
                show z₂ - unitStep 3 = z₁ by rw [← hst, add_sub_cancel_right],
                adjoint_inv_eq_star, Matrix.star_apply, adjoint_real]
            rw [hsign, hcol]
            have hspin := congrFun (congrFun mirrorSpin_plusProj_three s) t
            simp only [Matrix.mul_apply, Matrix.map_apply] at hspin
            rw [← hspin, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro β _
            ring
          · have hst' : ¬ y₂ + unitStep 3 = y₁ := mt hf_iff.mpr hst
            simp [hst, hst']
        · by_cases hst : z₂ + unitStep 3 = z₁
          · have hst' : y₁ + unitStep 3 = y₂ := hb_iff.mp hst
            rw [if_pos hst]
            simp only [if_pos hst', star_mul, hedge_real, adjoint_real]
            have hsign : edgeSign (retimedCut P 3) 3 y₁ = edgeSign (retimedCut P 3) 3 z₂ := by
              have h1 := retimed_normal_sign P hN 3 z₂
              rwa [hst, ← mirrorGluinoSite_eq_midReflect] at h1
            have hcol : adjoint (fermionLinks (x i) (y₁, 3)) a b =
                adjoint (fermionLinks (U i j) (z₂, 3)) b a := by
              have hp := pastLink_of_half_temporal P hP hN hy.1 (hst'.symm ▸ hy.2)
              have hfl : fermionLinks (x i) (y₁, 3) = fermionLinks (mirrorLinks (U i j)) (y₁, 3) :=
                (fermionLinks_eq_of_past y₁ 3 (hG i j _ hp.1).2 (hG i j _ hp.2).2).symm
              rw [hfl, mirrorLinks_eq_reflectGauge, fermion_reflect_normal hN1 3 y₁ (U i j),
                ← mirrorGluinoSite_eq_midReflect, show mirrorGluinoSite y₁ = z₁ from
                  mirrorGluinoSite_involutive z₁,
                show z₁ - unitStep 3 = z₂ by rw [← hst, add_sub_cancel_right],
                adjoint_inv_eq_star, Matrix.star_apply, adjoint_real]
            rw [hsign, hcol]
            have hspin := congrFun (congrFun mirrorSpin_minusProj_three s) t
            simp only [Matrix.mul_apply, Matrix.map_apply] at hspin
            rw [← hspin, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro β _
            ring
          · have hst' : ¬ y₁ + unitStep 3 = y₂ := mt hb_iff.mpr hst
            simp [hst, hst']
      · have hf_iff : z₁ + unitStep μ = z₂ ↔ y₁ + unitStep μ = y₂ := by
          have h1 : mirrorGluinoSite (z₁ + unitStep μ) = y₁ + unitStep μ := by
            rw [mirrorGluinoSite_eq_midReflect, midReflect_shift_tan 3 μ z₁ hμ,
              ← mirrorGluinoSite_eq_midReflect]
          constructor
          · intro h; rw [← h1, h]
          · intro h
            have h2 := congrArg mirrorGluinoSite (h1.trans h)
            simpa only [y₂, mirrorGluinoSite_involutive] using h2
        have hb_iff : z₂ + unitStep μ = z₁ ↔ y₂ + unitStep μ = y₁ := by
          have h1 : mirrorGluinoSite (z₂ + unitStep μ) = y₂ + unitStep μ := by
            rw [mirrorGluinoSite_eq_midReflect, midReflect_shift_tan 3 μ z₂ hμ,
              ← mirrorGluinoSite_eq_midReflect]
          constructor
          · intro h; rw [← h1, h]
          · intro h
            have h2 := congrArg mirrorGluinoSite (h1.trans h)
            simpa only [y₁, mirrorGluinoSite_involutive] using h2
        congr 1
        · by_cases hst : z₁ + unitStep μ = z₂
          · have hst' : y₁ + unitStep μ = y₂ := hf_iff.mp hst
            rw [if_pos hst]
            simp only [if_pos hst', star_mul, hedge_real, adjoint_real]
            have hsign : edgeSign (retimedCut P 3) μ y₁ = edgeSign (retimedCut P 3) μ z₁ := by
              rw [show y₁ = midReflect 3 z₁ from mirrorGluinoSite_eq_midReflect z₁]
              exact retimed_tangent_sign P 3 μ z₁ hμ
            have hcol : fermionLinks (x i) (y₁, μ) = fermionLinks (U i j) (z₁, μ) := by
              have hp := pastLink_of_half_spatial P hP hN hy.1 hμ
              have hfl : fermionLinks (x i) (y₁, μ) = fermionLinks (mirrorLinks (U i j)) (y₁, μ) :=
                (fermionLinks_eq_of_past y₁ μ (hG i j _ hp.1).2 (hG i j _ hp.2).2).symm
              rw [hfl, mirrorLinks_eq_reflectGauge, fermion_reflect_tangent hN1 3 μ y₁ (U i j) hμ,
                ← mirrorGluinoSite_eq_midReflect, mirrorGluinoSite_involutive]
            rw [hsign, hcol]
            have hspin := congrFun (congrFun (mirrorSpin_minusProj_spatial μ hμ) s) t
            simp only [Matrix.mul_apply, Matrix.map_apply] at hspin
            rw [← hspin, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro β _
            ring
          · have hst' : ¬ y₁ + unitStep μ = y₂ := mt hf_iff.mpr hst
            simp [hst, hst']
        · by_cases hst : z₂ + unitStep μ = z₁
          · have hst' : y₂ + unitStep μ = y₁ := hb_iff.mp hst
            rw [if_pos hst]
            simp only [if_pos hst', star_mul, hedge_real, adjoint_real]
            have hsign : edgeSign (retimedCut P 3) μ y₂ = edgeSign (retimedCut P 3) μ z₂ := by
              rw [show y₂ = midReflect 3 z₂ from mirrorGluinoSite_eq_midReflect z₂]
              exact retimed_tangent_sign P 3 μ z₂ hμ
            have hcol : fermionLinks (x i) (y₂, μ) = fermionLinks (U i j) (z₂, μ) := by
              have hp := pastLink_of_half_spatial P hP hN hy.2 hμ
              have hfl : fermionLinks (x i) (y₂, μ) = fermionLinks (mirrorLinks (U i j)) (y₂, μ) :=
                (fermionLinks_eq_of_past y₂ μ (hG i j _ hp.1).2 (hG i j _ hp.2).2).symm
              rw [hfl, mirrorLinks_eq_reflectGauge, fermion_reflect_tangent hN1 3 μ y₂ (U i j) hμ,
                ← mirrorGluinoSite_eq_midReflect, mirrorGluinoSite_involutive]
            rw [hsign, hcol]
            have hspin := congrFun (congrFun (mirrorSpin_plusProj_spatial μ hμ) s) t
            simp only [Matrix.mul_apply, Matrix.map_apply] at hspin
            rw [← hspin, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro β _
            ring
          · have hst' : ¬ y₂ + unitStep μ = y₁ := mt hb_iff.mpr hst
            simp [hst, hst']
  · have hy : ¬ (isHalfSite y₁ ∧ isHalfSite y₂) := mt hyiff.mp hz
    rw [if_neg hz, if_neg hy]

/-- Midplane color factorization under `Glued U x`. -/
lemma midplane_color_factor (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {k : ℕ} {U : Fin k → Fin k → GaugeField (N * 2)} {x : Fin k → GaugeField (N * 2)}
    (hG : Glued U x) (i j : Fin k) (y : Lattice N) (hy : y 3 = (P : ZMod N.val)) (a b : Fin 3) :
    adjoint (fermionLinks (U i j) (mirrorGluinoSite y, 3)) a b =
      ∑ c : Fin 3,
        backwardColor (x i) (mirrorGluinoSite y) 3 a c *
        backwardColor (x j) (mirrorGluinoSite y) 3 b c := by
  let xP := mirrorGluinoSite y
  have hPval : ((P : ZMod N.val)).val = P := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hxP_val : (xP 3).val = P - 1 := by
    rw [show xP = midReflect 3 y from mirrorGluinoSite_eq_midReflect y,
      show midReflect 3 y 3 = -y 3 - 1 by simp [midReflect],
      val_mid_reflect (by omega : N.val ≠ 1), hy, hPval]
    omega
  have hcross : 2 * (xP 3).val + 2 = N.val := by omega
  have htags := crossing_midplane_tags xP 3 hcross
  have hp2 : PastLink (fineSite xP + unitStep (N := N * 2) 3, 3) :=
    (pastLink_iff_allowed_minus _).mpr (Or.inr htags.2)
  have hmir_site : mirrorSite (fineSite xP + unitStep (N := N * 2) 3) - unitStep (N := N * 2) 3 =
      fineSite xP := by
    funext μ
    by_cases hμ : μ = 3
    · subst hμ
      apply ZMod.val_injective (N * 2 : ℕ+).val
      have hf := fineSite_val xP 3
      have h3 : (fineSite xP + unitStep (N := N * 2) 3) 3 = (N.val : ZMod (N * 2 : ℕ+).val) := by
        apply ZMod.val_injective (N * 2 : ℕ+).val
        rw [val_shift_normal (N := N), hf, Nat.mod_eq_of_lt (by omega),
          ZMod.val_natCast, Nat.mod_eq_of_lt (by change N.val < N.val * 2; omega)]
        omega
      have hnegN : -(N.val : ZMod (N * 2 : ℕ+).val) = (N.val : ZMod (N * 2 : ℕ+).val) := by
        have hz : (N.val : ZMod (N * 2 : ℕ+).val) + (N.val : ZMod (N * 2 : ℕ+).val) = 0 := by
          rw [← Nat.cast_add, show N.val + N.val = (N * 2 : ℕ+).val by change N.val + N.val = N.val * 2; omega,
            ZMod.natCast_self]
        exact (eq_neg_of_add_eq_zero_left hz).symm
      have hlhs : (mirrorSite (fineSite xP + unitStep (N := N * 2) 3) - unitStep (N := N * 2) 3) 3 =
          (N.val : ZMod (N * 2 : ℕ+).val) - 1 := by
        rw [Pi.sub_apply, show mirrorSite (fineSite xP + unitStep (N := N * 2) 3) 3 =
            -((fineSite xP + unitStep (N := N * 2) 3) 3) by simp [mirrorSite],
          h3, hnegN, show unitStep (N := N * 2) 3 3 = 1 by simp [unitStep]]
      rw [hlhs, hf]
      have hsub : ((N.val : ZMod (N * 2 : ℕ+).val) - 1) = (((N.val - 1 : ℕ) : ZMod (N * 2 : ℕ+).val)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N.val), Nat.cast_one]
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by change _ < N.val * 2; omega)]
      omega
    · rw [Pi.sub_apply, show mirrorSite (fineSite xP + unitStep (N := N * 2) 3) μ =
          (fineSite xP + unitStep (N := N * 2) 3) μ by simp [mirrorSite, hμ],
        Pi.add_apply, add_sub_cancel_right]
  have hfwd : forwardColor (U i j) xP 3 = backwardColor (x i) xP 3 := by
    funext r c
    unfold forwardColor backwardColor
    have hm := (hG i j _ hp2).2
    simp only [mirrorLinks, ↓reduceIte] at hm
    rw [mirrorSite_eq_reflectSite, reflectSite_shift_normal, ← mirrorSite_eq_reflectSite,
      hmir_site] at hm
    have hU : U i j (fineSite xP, 3) = (x i (fineSite xP + unitStep (N := N * 2) 3, 3))⁻¹ := by
      rw [← hm, inv_inv]
    rw [hU]
  have hbwd : backwardColor (U i j) xP 3 = backwardColor (x j) xP 3 := by
    funext r c
    unfold backwardColor
    rw [(hG i j _ hp2).1]
  rw [fermion_cross_color, hfwd, hbwd]
  apply Finset.sum_congr rfl; intro c _
  congr 1
  unfold backwardColor
  exact adjoint_real _ b c

/-- Wrap color factorization under `Glued U x`. -/
lemma wrap_color_factor (P : ℕ) (_hP : 0 < P) (hN : N.val = 2 * P)
    {k : ℕ} {U : Fin k → Fin k → GaugeField (N * 2)} {x : Fin k → GaugeField (N * 2)}
    (hG : Glued U x) (i j : Fin k) (y : Lattice N) (hy : (y 3).val + 1 = N.val) (a b : Fin 3) :
    adjoint (fermionLinks (U i j) (y, 3)) b a =
      ∑ c : Fin 3, forwardColor (x i) y 3 a c * forwardColor (x j) y 3 b c := by
  have htags := crossing_wrap_tags y 3 hy
  have hp1 : PastLink (fineSite y, 3) := (pastLink_iff_allowed_minus _).mpr (Or.inr htags.1)
  have hmir_site : mirrorSite (fineSite y) - unitStep (N := N * 2) 3 =
      fineSite y + unitStep (N := N * 2) 3 := by
    funext μ
    by_cases hμ : μ = 3
    · subst hμ
      have hN2val : (N * 2 : ℕ+).val = N.val * 2 := rfl
      have hf := fineSite_val y 3
      have h3 : fineSite y 3 = (-1 : ZMod (N * 2 : ℕ+).val) := by
        apply ZMod.val_injective (N * 2 : ℕ+).val
        have h1 : (-1 : ZMod (N * 2 : ℕ+).val) =
            (((N.val * 2 - 1 : ℕ) : ZMod (N * 2 : ℕ+).val)) := by
          have hsub : ((N.val * 2 - 1 : ℕ) : ZMod (N * 2 : ℕ+).val) =
              ((N.val * 2 : ℕ) : ZMod (N * 2 : ℕ+).val) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N.val * 2), Nat.cast_one]
          rw [hsub, ← hN2val, ZMod.natCast_self, zero_sub]
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [hN2val]; omega), hf]
        omega
      have hlhs : (mirrorSite (fineSite y) - unitStep (N := N * 2) 3) 3 = 0 := by
        rw [Pi.sub_apply, show mirrorSite (fineSite y) 3 = -(fineSite y 3) by simp [mirrorSite],
          h3, neg_neg, show unitStep (N := N * 2) 3 3 = 1 by simp [unitStep], sub_self]
      have hrhs : (fineSite y + unitStep (N := N * 2) 3) 3 = 0 := by
        rw [Pi.add_apply, h3, show unitStep (N := N * 2) 3 3 = 1 by simp [unitStep],
          neg_add_cancel]
      rw [hlhs, hrhs]
    · rw [Pi.sub_apply, Pi.add_apply,
        show mirrorSite (fineSite y) μ = fineSite y μ by simp [mirrorSite, hμ],
        show unitStep (N := N * 2) 3 μ = 0 by unfold unitStep; exact Pi.single_eq_of_ne hμ _,
        sub_zero, add_zero]
  have hfwd : forwardColor (U i j) y 3 = forwardColor (x j) y 3 := by
    funext r c
    unfold forwardColor
    rw [(hG i j _ hp1).1]
  have hbwd : backwardColor (U i j) y 3 = forwardColor (x i) y 3 := by
    funext r c
    unfold backwardColor forwardColor
    have hm := (hG i j _ hp1).2
    simp only [mirrorLinks, ↓reduceIte] at hm
    rw [mirrorSite_eq_reflectSite, reflectSite_shift_normal, ← mirrorSite_eq_reflectSite,
      hmir_site] at hm
    rw [← hm]
  rw [fermion_cross_color, hfwd, hbwd]
  apply Finset.sum_congr rfl; intro c _
  unfold forwardColor
  rw [adjoint_real _ a c, mul_comm]

/-- **Identity 3**: the crossing blocks `W_{+-} + W_{-+}` equal the sum of midplane and wrap
crossing `bondMat` terms (valid for ALL `P ≥ 1`, including `P = 1`). -/
lemma wilson_cross_eq (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {k : ℕ} {U : Fin k → Fin k → GaugeField (N * 2)} {x : Fin k → GaugeField (N * 2)}
    (hG : Glued U x) (i j : Fin k) :
    restrictMat (fun z => ¬ isHalfSite z) isHalfSite
        (wilson (retimedCut P 3) (fermionLinks (U i j))) +
      restrictMat isHalfSite (fun z => ¬ isHalfSite z)
        (wilson (retimedCut P 3) (fermionLinks (U i j))) =
      (∑ y : Lattice N, if y 3 = (P : ZMod N.val) then
          bondMat (mirrorGluinoSite y) y (minusProj 3) (plusProj 3)
            (Matrix.of fun a b => ∑ c : Fin 3,
              backwardColor (x i) (mirrorGluinoSite y) 3 a c *
              backwardColor (x j) (mirrorGluinoSite y) 3 b c)
        else 0) +
      (∑ y : Lattice N, if (y 3).val + 1 = N.val then
          bondMat (mirrorGluinoSite y) y (-plusProj 3) (-minusProj 3)
            (Matrix.of fun a b => ∑ c : Fin 3,
              forwardColor (x i) y 3 a c * forwardColor (x j) y 3 b c)
        else 0) := by
  have hPval : ((P : ZMod N.val)).val = P := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hN1 : N.val ≠ 1 := by omega
  have hmid_step : ∀ z y : Lattice N,
      (¬ isHalfSite z ∧ isHalfSite y ∧ z + unitStep 3 = y) ↔
      (y 3 = (P : ZMod N.val) ∧ z = mirrorGluinoSite y) := by
    intro z y
    constructor
    · rintro ⟨hz, hy, hstep⟩
      have hzlt : (z 3).val < P := by
        have := (isHalfSite_iff_ge P hP hN z).not.mp hz; omega
      have hyge : P ≤ (y 3).val := (isHalfSite_iff_ge P hP hN y).mp hy
      have hv : (y 3).val = ((z 3).val + 1) % N.val := by
        rw [← hstep, Pi.add_apply, show unitStep (N := N) 3 3 = 1 by simp [unitStep],
          ZMod.val_add, ZMod.val_one'' hN1]
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      have hzval : (z 3).val = P - 1 := by omega
      have hyval : (y 3).val = P := by omega
      have hyP : y 3 = (P : ZMod N.val) := by
        apply ZMod.val_injective N.val; rw [hyval, hPval]
      refine ⟨hyP, ?_⟩
      funext μ
      by_cases hμ : μ = 3
      · subst hμ
        apply ZMod.val_injective N.val
        rw [show mirrorGluinoSite y 3 = -y 3 - 1 by simp [mirrorGluinoSite]; abel,
          val_mid_reflect hN1, hyval, hzval]
        omega
      · have := congrFun hstep μ
        simpa [unitStep, Pi.single_eq_of_ne (Ne.symm hμ), mirrorGluinoSite, hμ] using this
    · rintro ⟨hyP, rfl⟩
      have hy : isHalfSite y := (isHalfSite_iff_ge P hP hN y).mpr (by rw [hyP, hPval])
      have hz : ¬ isHalfSite (mirrorGluinoSite y) := by
        rw [isHalfSite_mirror_iff P hP hN]; exact not_not.mpr hy
      refine ⟨hz, hy, ?_⟩
      funext μ
      by_cases hμ : μ = 3
      · subst hμ
        apply ZMod.val_injective N.val
        have hmv : (mirrorGluinoSite y 3).val = P - 1 := by
          rw [show mirrorGluinoSite y 3 = -y 3 - 1 by simp [mirrorGluinoSite]; abel,
            val_mid_reflect hN1, hyP, hPval]
          omega
        rw [Pi.add_apply, show unitStep (N := N) 3 3 = 1 by simp [unitStep],
          ZMod.val_add, ZMod.val_one'' hN1, hmv, Nat.mod_eq_of_lt (by omega), hyP, hPval]
        omega
      · simp [unitStep, mirrorGluinoSite, hμ]
  have hwrap_step : ∀ y z : Lattice N,
      (isHalfSite y ∧ ¬ isHalfSite z ∧ y + unitStep 3 = z) ↔
      ((y 3).val + 1 = N.val ∧ z = mirrorGluinoSite y) := by
    intro y z
    constructor
    · rintro ⟨hy, hz, hstep⟩
      have hyge : P ≤ (y 3).val := (isHalfSite_iff_ge P hP hN y).mp hy
      have hylt : (y 3).val < N.val := ZMod.val_lt (y 3)
      have hzlt : (z 3).val < P := by
        have := (isHalfSite_iff_ge P hP hN z).not.mp hz; omega
      have hv : (z 3).val = ((y 3).val + 1) % N.val := by
        rw [← hstep, Pi.add_apply, show unitStep (N := N) 3 3 = 1 by simp [unitStep],
          ZMod.val_add, ZMod.val_one'' hN1]
      have hyw : (y 3).val + 1 = N.val := by
        by_contra h
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have hzval : (z 3).val = 0 := by rw [hyw, Nat.mod_self] at hv; exact hv
      refine ⟨hyw, ?_⟩
      funext μ
      by_cases hμ : μ = 3
      · subst hμ
        apply ZMod.val_injective N.val
        rw [show mirrorGluinoSite y 3 = -y 3 - 1 by simp [mirrorGluinoSite]; abel,
          val_mid_reflect hN1, hzval]
        omega
      · have := congrFun hstep μ
        simpa [unitStep, Pi.single_eq_of_ne (Ne.symm hμ), mirrorGluinoSite, hμ] using this.symm
    · rintro ⟨hyw, rfl⟩
      have hy : isHalfSite y := (isHalfSite_iff_ge P hP hN y).mpr (by omega)
      have hz : ¬ isHalfSite (mirrorGluinoSite y) := by
        rw [isHalfSite_mirror_iff P hP hN]; exact not_not.mpr hy
      refine ⟨hy, hz, ?_⟩
      funext μ
      by_cases hμ : μ = 3
      · subst hμ
        apply ZMod.val_injective N.val
        have hmv : (mirrorGluinoSite y 3).val = 0 := by
          rw [show mirrorGluinoSite y 3 = -y 3 - 1 by simp [mirrorGluinoSite]; abel,
            val_mid_reflect hN1]
          omega
        rw [Pi.add_apply, show unitStep (N := N) 3 3 = 1 by simp [unitStep],
          ZMod.val_add, ZMod.val_one'' hN1, hyw, Nat.mod_self, hmv]
      · simp [unitStep, mirrorGluinoSite, hμ]
  ext ⟨z₁, s, a⟩ ⟨z₂, t, b⟩
  simp only [Matrix.add_apply, Matrix.sum_apply, restrictMat, Matrix.of_apply]
  by_cases hpm : ¬ isHalfSite z₁ ∧ isHalfSite z₂
  · have hmp : ¬ (isHalfSite z₁ ∧ ¬ isHalfSite z₂) := fun h => hpm.1 h.1
    rw [if_pos hpm, if_neg hmp, add_zero, wilson_entry]
    have hne : z₁ ≠ z₂ := fun h => hpm.1 (h ▸ hpm.2)
    have h1 : (1 : FieldOp N) (z₁, s, a) (z₂, t, b) = 0 := by simp [hne]
    rw [h1, mul_zero, zero_sub]
    have hspatial : ∀ μ : Fin 4, μ ≠ 3 →
        (if z₁ + unitStep μ = z₂ then
          edgeSign (retimedCut P 3) μ z₁ * minusProj μ s t * adjoint (fermionLinks (U i j) (z₁, μ)) a b
        else 0) +
        (if z₂ + unitStep μ = z₁ then
          edgeSign (retimedCut P 3) μ z₂ * plusProj μ s t * adjoint (fermionLinks (U i j) (z₂, μ)) b a
        else 0) = 0 := by
      intro μ hμ
      have hno1 : z₁ + unitStep μ ≠ z₂ := by
        intro h
        have h3 : z₁ 3 = z₂ 3 := by
          have := congrFun h 3
          simpa [unitStep, Pi.single_eq_of_ne (Ne.symm hμ)] using this
        apply hpm.1
        rw [isHalfSite_iff_ge P hP hN, h3]
        exact (isHalfSite_iff_ge P hP hN z₂).mp hpm.2
      have hno2 : z₂ + unitStep μ ≠ z₁ := by
        intro h
        have h3 : z₂ 3 = z₁ 3 := by
          have := congrFun h 3
          simpa [unitStep, Pi.single_eq_of_ne (Ne.symm hμ)] using this
        apply hpm.1
        rw [isHalfSite_iff_ge P hP hN, ← h3]
        exact (isHalfSite_iff_ge P hP hN z₂).mp hpm.2
      simp [hno1, hno2]
    rw [Finset.sum_eq_single (3 : Fin 4) (fun μ _ hμ => hspatial μ hμ) (by simp), neg_add]
    have hR1 : (∑ y : Lattice N,
        (if y 3 = (P : ZMod N.val) then
          bondMat (mirrorGluinoSite y) y (minusProj 3) (plusProj 3)
            (Matrix.of fun a b => ∑ c : Fin 3,
              backwardColor (x i) (mirrorGluinoSite y) 3 a c *
              backwardColor (x j) (mirrorGluinoSite y) 3 b c)
        else 0) (z₁, s, a) (z₂, t, b)) =
        -(if z₁ + unitStep 3 = z₂ then
          edgeSign (retimedCut P 3) 3 z₁ * minusProj 3 s t * adjoint (fermionLinks (U i j) (z₁, 3)) a b
        else 0) := by
      rw [Finset.sum_eq_single z₂]
      · by_cases hm : z₁ + unitStep 3 = z₂
        · obtain ⟨hyP, hz1⟩ := (hmid_step z₁ z₂).mp ⟨hpm.1, hpm.2, hm⟩
          rw [if_pos hyP, if_pos hm]
          have hno : ¬ (z₁ = z₂ ∧ z₂ = mirrorGluinoSite z₂) := fun h => hne h.1
          simp only [bondMat, Matrix.of_apply, if_neg hno, add_zero]
          simp only [hz1, and_self, ↓reduceIte]
          have hxP_val : (mirrorGluinoSite z₂ 3).val + 1 = P := by
            rw [show mirrorGluinoSite z₂ 3 = -z₂ 3 - 1 by simp [mirrorGluinoSite]; abel,
              val_mid_reflect hN1, hyP, hPval]
            omega
          rw [exit_has_ap P hP hN 3 (mirrorGluinoSite z₂) hxP_val,
            midplane_color_factor P hP hN hG i j z₂ hyP a b]
          ring
        · rw [if_neg hm, neg_zero]
          by_cases hyP : z₂ 3 = (P : ZMod N.val)
          · rw [if_pos hyP]
            have hne1 : z₁ ≠ mirrorGluinoSite z₂ := fun h =>
              hm ((hmid_step z₁ z₂).mpr ⟨hyP, h⟩).2.2
            have hno1 : ¬ (z₁ = mirrorGluinoSite z₂ ∧ z₂ = z₂) := fun h => hne1 h.1
            have hno2 : ¬ (z₁ = z₂ ∧ z₂ = mirrorGluinoSite z₂) := fun h => hne h.1
            rw [bondMat, Matrix.of_apply, if_neg hno1, if_neg hno2, add_zero]
          · simp [hyP]
      · intro y _ hy
        by_cases hyP : y 3 = (P : ZMod N.val)
        · rw [if_pos hyP]
          have hno1 : ¬ (z₁ = mirrorGluinoSite y ∧ z₂ = y) := fun h => hy h.2.symm
          have hno2 : ¬ (z₁ = y ∧ z₂ = mirrorGluinoSite y) := by
            intro h
            have hy_half : isHalfSite y := (isHalfSite_iff_ge P hP hN y).mpr (by rw [hyP, hPval])
            exact hpm.1 (h.1 ▸ hy_half)
          simp only [bondMat, Matrix.of_apply, if_neg hno1, if_neg hno2, add_zero]
        · simp [hyP]
      · simp
    have hR2 : (∑ y : Lattice N,
        (if (y 3).val + 1 = N.val then
          bondMat (mirrorGluinoSite y) y (-plusProj 3) (-minusProj 3)
            (Matrix.of fun a b => ∑ c : Fin 3,
              forwardColor (x i) y 3 a c * forwardColor (x j) y 3 b c)
        else 0) (z₁, s, a) (z₂, t, b)) =
        -(if z₂ + unitStep 3 = z₁ then
          edgeSign (retimedCut P 3) 3 z₂ * plusProj 3 s t * adjoint (fermionLinks (U i j) (z₂, 3)) b a
        else 0) := by
      rw [Finset.sum_eq_single z₂]
      · by_cases hw : z₂ + unitStep 3 = z₁
        · obtain ⟨hyw, hz1⟩ := (hwrap_step z₂ z₁).mp ⟨hpm.2, hpm.1, hw⟩
          rw [if_pos hyw, if_pos hw]
          have hno : ¬ (z₁ = z₂ ∧ z₂ = mirrorGluinoSite z₂) := fun h => hne h.1
          simp only [bondMat, Matrix.of_apply, if_neg hno, add_zero, Matrix.neg_apply]
          simp only [hz1, and_self, ↓reduceIte]
          rw [wrap_no_ap P hP hN 3 z₂ hyw, wrap_color_factor P hP hN hG i j z₂ hyw a b]
          ring
        · rw [if_neg hw, neg_zero]
          by_cases hyw : (z₂ 3).val + 1 = N.val
          · rw [if_pos hyw]
            have hne1 : z₁ ≠ mirrorGluinoSite z₂ := fun h =>
              hw ((hwrap_step z₂ z₁).mpr ⟨hyw, h⟩).2.2
            have hno1 : ¬ (z₁ = mirrorGluinoSite z₂ ∧ z₂ = z₂) := fun h => hne1 h.1
            have hno2 : ¬ (z₁ = z₂ ∧ z₂ = mirrorGluinoSite z₂) := fun h => hne h.1
            rw [bondMat, Matrix.of_apply, if_neg hno1, if_neg hno2, add_zero]
          · simp [hyw]
      · intro y _ hy
        by_cases hyw : (y 3).val + 1 = N.val
        · rw [if_pos hyw]
          have hno1 : ¬ (z₁ = mirrorGluinoSite y ∧ z₂ = y) := fun h => hy h.2.symm
          have hno2 : ¬ (z₁ = y ∧ z₂ = mirrorGluinoSite y) := by
            intro h
            have hy_half : isHalfSite y := (isHalfSite_iff_ge P hP hN y).mpr (by omega)
            exact hpm.1 (h.1 ▸ hy_half)
          simp only [bondMat, Matrix.of_apply, if_neg hno1, if_neg hno2, add_zero]
        · simp [hyw]
      · simp
    rw [hR1, hR2]
  · by_cases hmp : isHalfSite z₁ ∧ ¬ isHalfSite z₂
    · rw [if_neg hpm, if_pos hmp, zero_add, wilson_entry]
      have hne : z₁ ≠ z₂ := fun h => hmp.2 (h ▸ hmp.1)
      have h1 : (1 : FieldOp N) (z₁, s, a) (z₂, t, b) = 0 := by simp [hne]
      rw [h1, mul_zero, zero_sub]
      have hspatial : ∀ μ : Fin 4, μ ≠ 3 →
          (if z₁ + unitStep μ = z₂ then
            edgeSign (retimedCut P 3) μ z₁ * minusProj μ s t * adjoint (fermionLinks (U i j) (z₁, μ)) a b
          else 0) +
          (if z₂ + unitStep μ = z₁ then
            edgeSign (retimedCut P 3) μ z₂ * plusProj μ s t * adjoint (fermionLinks (U i j) (z₂, μ)) b a
          else 0) = 0 := by
        intro μ hμ
        have hno1 : z₁ + unitStep μ ≠ z₂ := by
          intro h
          have h3 : z₁ 3 = z₂ 3 := by
            have := congrFun h 3
            simpa [unitStep, Pi.single_eq_of_ne (Ne.symm hμ)] using this
          apply hmp.2
          rw [isHalfSite_iff_ge P hP hN, ← h3]
          exact (isHalfSite_iff_ge P hP hN z₁).mp hmp.1
        have hno2 : z₂ + unitStep μ ≠ z₁ := by
          intro h
          have h3 : z₂ 3 = z₁ 3 := by
            have := congrFun h 3
            simpa [unitStep, Pi.single_eq_of_ne (Ne.symm hμ)] using this
          apply hmp.2
          rw [isHalfSite_iff_ge P hP hN, h3]
          exact (isHalfSite_iff_ge P hP hN z₁).mp hmp.1
        simp [hno1, hno2]
      rw [Finset.sum_eq_single (3 : Fin 4) (fun μ _ hμ => hspatial μ hμ) (by simp), neg_add, add_comm]
      have hR1 : (∑ y : Lattice N,
          (if y 3 = (P : ZMod N.val) then
            bondMat (mirrorGluinoSite y) y (minusProj 3) (plusProj 3)
              (Matrix.of fun a b => ∑ c : Fin 3,
                backwardColor (x i) (mirrorGluinoSite y) 3 a c *
                backwardColor (x j) (mirrorGluinoSite y) 3 b c)
          else 0) (z₁, s, a) (z₂, t, b)) =
          -(if z₂ + unitStep 3 = z₁ then
            edgeSign (retimedCut P 3) 3 z₂ * plusProj 3 s t * adjoint (fermionLinks (U i j) (z₂, 3)) b a
          else 0) := by
        rw [Finset.sum_eq_single z₁]
        · by_cases hm : z₂ + unitStep 3 = z₁
          · obtain ⟨hyP, hz2⟩ := (hmid_step z₂ z₁).mp ⟨hmp.2, hmp.1, hm⟩
            rw [if_pos hyP, if_pos hm]
            have hno : ¬ (z₁ = mirrorGluinoSite z₁ ∧ z₂ = z₁) := fun h => hne h.2.symm
            simp only [bondMat, Matrix.of_apply, if_neg hno, zero_add]
            simp only [hz2, and_self, ↓reduceIte]
            have hxP_val : (mirrorGluinoSite z₁ 3).val + 1 = P := by
              rw [show mirrorGluinoSite z₁ 3 = -z₁ 3 - 1 by simp [mirrorGluinoSite]; abel,
                val_mid_reflect hN1, hyP, hPval]
              omega
            rw [exit_has_ap P hP hN 3 (mirrorGluinoSite z₁) hxP_val,
              midplane_color_factor P hP hN hG i j z₁ hyP b a]
            ring
          · rw [if_neg hm, neg_zero]
            by_cases hyP : z₁ 3 = (P : ZMod N.val)
            · rw [if_pos hyP]
              have hne2 : z₂ ≠ mirrorGluinoSite z₁ := fun h =>
                hm ((hmid_step z₂ z₁).mpr ⟨hyP, h⟩).2.2
              have hno1 : ¬ (z₁ = mirrorGluinoSite z₁ ∧ z₂ = z₁) := fun h => hne h.2.symm
              have hno2 : ¬ (z₁ = z₁ ∧ z₂ = mirrorGluinoSite z₁) := fun h => hne2 h.2
              rw [bondMat, Matrix.of_apply, if_neg hno1, if_neg hno2, add_zero]
            · simp [hyP]
        · intro y _ hy
          by_cases hyP : y 3 = (P : ZMod N.val)
          · rw [if_pos hyP]
            have hno1 : ¬ (z₁ = mirrorGluinoSite y ∧ z₂ = y) := by
              intro h
              have hy_half : isHalfSite y := (isHalfSite_iff_ge P hP hN y).mpr (by rw [hyP, hPval])
              exact hmp.2 (h.2 ▸ hy_half)
            have hno2 : ¬ (z₁ = y ∧ z₂ = mirrorGluinoSite y) := fun h => hy h.1.symm
            simp only [bondMat, Matrix.of_apply, if_neg hno1, if_neg hno2, add_zero]
          · simp [hyP]
        · simp
      have hR2 : (∑ y : Lattice N,
          (if (y 3).val + 1 = N.val then
            bondMat (mirrorGluinoSite y) y (-plusProj 3) (-minusProj 3)
              (Matrix.of fun a b => ∑ c : Fin 3,
                forwardColor (x i) y 3 a c * forwardColor (x j) y 3 b c)
          else 0) (z₁, s, a) (z₂, t, b)) =
          -(if z₁ + unitStep 3 = z₂ then
            edgeSign (retimedCut P 3) 3 z₁ * minusProj 3 s t * adjoint (fermionLinks (U i j) (z₁, 3)) a b
          else 0) := by
        rw [Finset.sum_eq_single z₁]
        · by_cases hw : z₁ + unitStep 3 = z₂
          · obtain ⟨hyw, hz2⟩ := (hwrap_step z₁ z₂).mp ⟨hmp.1, hmp.2, hw⟩
            rw [if_pos hyw, if_pos hw]
            have hno : ¬ (z₁ = mirrorGluinoSite z₁ ∧ z₂ = z₁) := fun h => hne h.2.symm
            simp only [bondMat, Matrix.of_apply, if_neg hno, zero_add, Matrix.neg_apply]
            simp only [hz2, and_self, ↓reduceIte]
            rw [wrap_no_ap P hP hN 3 z₁ hyw, wrap_color_factor P hP hN hG i j z₁ hyw b a]
            ring
          · rw [if_neg hw, neg_zero]
            by_cases hyw : (z₁ 3).val + 1 = N.val
            · rw [if_pos hyw]
              have hne2 : z₂ ≠ mirrorGluinoSite z₁ := fun h =>
                hw ((hwrap_step z₁ z₂).mpr ⟨hyw, h⟩).2.2
              have hno1 : ¬ (z₁ = mirrorGluinoSite z₁ ∧ z₂ = z₁) := fun h => hne h.2.symm
              have hno2 : ¬ (z₁ = z₁ ∧ z₂ = mirrorGluinoSite z₁) := fun h => hne2 h.2
              rw [bondMat, Matrix.of_apply, if_neg hno1, if_neg hno2, add_zero]
            · simp [hyw]
        · intro y _ hy
          by_cases hyw : (y 3).val + 1 = N.val
          · rw [if_pos hyw]
            have hno1 : ¬ (z₁ = mirrorGluinoSite y ∧ z₂ = y) := by
              intro h
              have hy_half : isHalfSite y := (isHalfSite_iff_ge P hP hN y).mpr (by omega)
              exact hmp.2 (h.2 ▸ hy_half)
            have hno2 : ¬ (z₁ = y ∧ z₂ = mirrorGluinoSite y) := fun h => hy h.1.symm
            simp only [bondMat, Matrix.of_apply, if_neg hno1, if_neg hno2, add_zero]
          · simp [hyw]
        · simp
      rw [hR1, hR2]
    · rw [if_neg hpm, if_neg hmp, add_zero]
      have hsame : isHalfSite z₁ ↔ isHalfSite z₂ := by
        constructor
        · intro h1; by_contra h2; exact hmp ⟨h1, h2⟩
        · intro h2; by_contra h1; exact hpm ⟨h1, h2⟩
      have hno_pair : ∀ y : Lattice N,
          ¬ (z₁ = mirrorGluinoSite y ∧ z₂ = y) ∧ ¬ (z₁ = y ∧ z₂ = mirrorGluinoSite y) := by
        intro y
        constructor
        · rintro ⟨h1, h2⟩
          have hm := isHalfSite_mirror_iff P hP hN y
          rw [← h1, ← h2] at hm
          have hc := hsame.symm.trans hm
          by_cases h : isHalfSite z₂ <;> simp [h] at hc
        · rintro ⟨h1, h2⟩
          have hm := isHalfSite_mirror_iff P hP hN y
          rw [← h2, ← h1] at hm
          have hc := hsame.trans hm
          by_cases h : isHalfSite z₁ <;> simp [h] at hc
      have hzero1 : (∑ y : Lattice N,
          (if y 3 = (P : ZMod N.val) then
            bondMat (mirrorGluinoSite y) y (minusProj 3) (plusProj 3)
              (Matrix.of fun a b => ∑ c : Fin 3,
                backwardColor (x i) (mirrorGluinoSite y) 3 a c *
                backwardColor (x j) (mirrorGluinoSite y) 3 b c)
          else 0) (z₁, s, a) (z₂, t, b)) = 0 := by
        apply Finset.sum_eq_zero; intro y _
        by_cases hyP : y 3 = (P : ZMod N.val)
        · rw [if_pos hyP]
          simp only [bondMat, Matrix.of_apply, if_neg (hno_pair y).1, if_neg (hno_pair y).2, add_zero]
        · simp [hyP]
      have hzero2 : (∑ y : Lattice N,
          (if (y 3).val + 1 = N.val then
            bondMat (mirrorGluinoSite y) y (-plusProj 3) (-minusProj 3)
              (Matrix.of fun a b => ∑ c : Fin 3,
                forwardColor (x i) y 3 a c * forwardColor (x j) y 3 b c)
          else 0) (z₁, s, a) (z₂, t, b)) = 0 := by
        apply Finset.sum_eq_zero; intro y _
        by_cases hyw : (y 3).val + 1 = N.val
        · rw [if_pos hyw]
          simp only [bondMat, Matrix.of_apply, if_neg (hno_pair y).1, if_neg (hno_pair y).2, add_zero]
        · simp [hyw]
      rw [hzero1, hzero2, add_zero]

/-- **(L3) `HeatSplit`**: the heat operator of `γ₅ * movedWilson (fermionLinks (U i j))` splits
at the two reflection planes into internal half-space operators `D i` and crossing channel
operators `V e i`. -/
theorem heatSplit_proved : HeatSplit := by
  intro N θ k U x hEven hθ hGlued
  obtain ⟨P, hP_eq⟩ := hEven
  have hN : N.val = 2 * P := by omega
  have hP : 0 < P := by have := N.pos; omega
  have hPval : ((P : ZMod N.val)).val = P := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  let Wmm : Fin k → FieldOp N := fun i =>
    restrictMat isHalfSite isHalfSite (wilson (retimedCut P 3) (fermionLinks (x i)))
  let D : Fin k → Grassmann N →ₗ[ℂ] Grassmann N := fun i =>
    heat (onSpin (N := N) chargeConj) (Wmm i)
  let Idx := Bool × Lattice N × Fin 3 × Fin 2 × Fin 4
  let eIdx := Fintype.equivFin Idx
  let c : ℕ := Fintype.card Idx
  let Vraw : Idx → Fin k → Grassmann N →ₗ[ℂ] Grassmann N := fun ⟨isMid, y, col, ch, spinK⟩ i =>
    if isMid then
      if y 3 = (P : ZMod N.val) then
        crossOp y (fun a => backwardColor (x i) (mirrorGluinoSite y) 3 a col)
          (aMid ch spinK) (bMid ch spinK)
      else 0
    else
      if (y 3).val + 1 = N.val then
        crossOp y (fun a => forwardColor (x i) y 3 a col)
          (aWrap ch spinK) (bWrap ch spinK)
      else 0
  let V : Fin c → Fin k → Grassmann N →ₗ[ℂ] Grassmann N := fun e i => Vraw (eIdx.symm e) i
  refine ⟨c, D, V, ?_, ?_⟩
  · intro i s z hz hs
    refine ⟨⟨heat_half_minus_mem (Wmm i) (restrictMat_supportedOn isHalfSite isHalfSite _) hz,
             heat_ofParity _ _ hs⟩, ?_⟩
    intro e
    rcases heq : eIdx.symm e with ⟨isMid, y, col, ch, spinK⟩
    change Vraw (eIdx.symm e) i z ∈ halfSites N ∧ OfParity (-s) (Vraw (eIdx.symm e) i z)
    rw [heq]
    dsimp only [Vraw]
    cases isMid
    · by_cases hyw : (y 3).val + 1 = N.val
      · simp only [Bool.false_eq_true, ↓reduceIte, if_pos hyw]
        exact crossOp_mem_and_parity ((isHalfSite_iff_ge P hP hN y).mpr (by omega)) _ _ _ hz hs
      · simp only [Bool.false_eq_true, ↓reduceIte, if_neg hyw, LinearMap.zero_apply]
        exact ⟨zero_mem _, by unfold OfParity; simp⟩
    · by_cases hyP : y 3 = (P : ZMod N.val)
      · simp only [↓reduceIte, if_pos hyP]
        exact crossOp_mem_and_parity
          ((isHalfSite_iff_ge P hP hN y).mpr (by rw [hyP, hPval])) _ _ _ hz hs
      · simp only [↓reduceIte, if_neg hyP, LinearMap.zero_apply]
        exact ⟨zero_mem _, by unfold OfParity; simp⟩
  · intro i j s z₁ hz₁ z₂ hz₂ hs₁ _hs₂
    dsimp only
    rw [gammaFive_movedWilson_eq_retimed P hP hN (fermionLinks (U i j))]
    rw [restrictMat_split (wilson (retimedCut P 3) (fermionLinks (U i j))), heat_add, heat_add]
    simp only [LinearMap.add_apply]
    have hPart1 : heat (onSpin (N := N) chargeConj)
        (restrictMat isHalfSite isHalfSite (wilson (retimedCut P 3) (fermionLinks (U i j))))
        (θ z₁ * z₂) = θ z₁ * D j z₂ := by
      rw [wilson_mm_local P hP hN hGlued i j]
      exact heat_half_minus_action P hP hN hθ (Wmm j)
        (restrictMat_supportedOn isHalfSite isHalfSite _) hz₁ z₂
    have hPart2 : heat (onSpin (N := N) chargeConj)
        (restrictMat (fun z => ¬ isHalfSite z) (fun z => ¬ isHalfSite z)
          (wilson (retimedCut P 3) (fermionLinks (U i j))))
        (θ z₁ * z₂) = θ (D i z₁) * z₂ := by
      rw [wilson_pp_mirror P hP hN hGlued i j]
      have hsupp' := supportedOn_mirror_conj P hP hN
        (restrictMat_supportedOn isHalfSite isHalfSite
          (wilson (retimedCut P 3) (fermionLinks (x i))))
      rw [heat_half_plus_action hsupp' (θ z₁) hz₂]
      have hCM : (onSpin (N := N) chargeConj * Wmm i)ᵀ = -(onSpin (N := N) chargeConj * Wmm i) := by
        apply restrictMat_skew isHalfSite
        rw [← gammaFive_movedWilson_eq_retimed P hP hN (fermionLinks (x i))]
        exact (symmetries_proved N (fermionLinks (x i))).2
      have hCMs : (onSpin (N := N) chargeConj * star (Wmm i))ᵀ =
          -(onSpin (N := N) chargeConj * star (Wmm i)) := by
        dsimp only [Wmm]
        rw [restrictMat_star_eq]
        exact restrictMat_skew isHalfSite _ (charge_star_wilson_skew P hP hN (fermionLinks (x i)))
      exact congrArg (· * z₂) (mirror_heat_eq (Wmm i) hCM hCMs hθ z₁).symm
    have hPart3 : heat (onSpin (N := N) chargeConj)
        (restrictMat (fun z => ¬ isHalfSite z) isHalfSite
            (wilson (retimedCut P 3) (fermionLinks (U i j))) +
         restrictMat isHalfSite (fun z => ¬ isHalfSite z)
            (wilson (retimedCut P 3) (fermionLinks (U i j))))
        (θ z₁ * z₂) = ∑ e : Fin c, θ (V e i z₁) * V e j z₂ := by
      rw [wilson_cross_eq P hP hN hGlued i j, heat_add, heat_sum, heat_sum]
      simp only [LinearMap.add_apply, LinearMap.sum_apply]
      have hsum_V : (∑ e : Fin c, θ (V e i z₁) * V e j z₂) =
          (∑ y : Lattice N, if y 3 = (P : ZMod N.val) then
            ∑ col : Fin 3, ∑ ch : Fin 2, ∑ spinK : Fin 4,
              θ (crossOp y (fun a => backwardColor (x i) (mirrorGluinoSite y) 3 a col)
                  (aMid ch spinK) (bMid ch spinK) z₁) *
                crossOp y (fun b => backwardColor (x j) (mirrorGluinoSite y) 3 b col)
                  (aMid ch spinK) (bMid ch spinK) z₂
          else 0) +
          (∑ y : Lattice N, if (y 3).val + 1 = N.val then
            ∑ col : Fin 3, ∑ ch : Fin 2, ∑ spinK : Fin 4,
              θ (crossOp y (fun a => forwardColor (x i) y 3 a col)
                  (aWrap ch spinK) (bWrap ch spinK) z₁) *
                crossOp y (fun b => forwardColor (x j) y 3 b col)
                  (aWrap ch spinK) (bWrap ch spinK) z₂
          else 0) := by
        have hθ0 : θ 0 = 0 := by simpa using hθ.smul 0 0
        change (∑ e : Fin c, θ (Vraw (eIdx.symm e) i z₁) * Vraw (eIdx.symm e) j z₂) = _
        rw [eIdx.symm.sum_comp (fun idx => θ (Vraw idx i z₁) * Vraw idx j z₂)]
        dsimp only [Idx]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        congr 1
        · rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro y _
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          by_cases hyP : y 3 = (P : ZMod N.val)
          · simp [Vraw, hyP]
          · simp [Vraw, hyP, hθ0]
        · rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro y _
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          by_cases hyw : (y 3).val + 1 = N.val
          · simp [Vraw, hyw]
          · simp [Vraw, hyw, hθ0]
      rw [hsum_V]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro y _
        by_cases hyP : y 3 = (P : ZMod N.val)
        · rw [if_pos hyP, if_pos hyP]
          exact heat_bondMat_mid P hP hN hθ
            ((isHalfSite_iff_ge P hP hN y).mpr (by rw [hyP, hPval]))
            (backwardColor (x i) (mirrorGluinoSite y) 3)
            (backwardColor (x j) (mirrorGluinoSite y) 3)
            (fun a c => adjoint_real _ a c) (fun b c => adjoint_real _ b c)
            hz₁ hz₂ hs₁
        · rw [if_neg hyP, if_neg hyP, heat_zero, LinearMap.zero_apply]
      · apply Finset.sum_congr rfl; intro y _
        by_cases hyw : (y 3).val + 1 = N.val
        · rw [if_pos hyw, if_pos hyw]
          exact heat_bondMat_wrap P hP hN hθ
            ((isHalfSite_iff_ge P hP hN y).mpr (by omega))
            (forwardColor (x i) y 3) (forwardColor (x j) y 3)
            (fun a c => adjoint_real _ a c) (fun b c => adjoint_real _ b c)
            hz₁ hz₂ hs₁
        · rw [if_neg hyw, if_neg hyw, heat_zero, LinearMap.zero_apply]
    rw [hPart1, hPart2, hPart3, add_comm (θ z₁ * D j z₂)]

end LatticeWilsonSplit

end
end TargetAuxiliaryPositive
