import OriginalActualSixPhysicalRows851

/-! Original §12.2 individual protected row quadratic cancellation.
Fine/noise row subtract its OWN selected affine square before
absolute/Mayer pricing. Direct chord defect kept explicitly;
no appeal to global sum (10.9) to cancel a per-label coefficient.
Coarse clamp is identity on the genuine good branch incl equality.
Physical Taylor jets are supplied by true hard2/copied predictor. -/
noncomputable section
namespace XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
variable (D:Rows F B C K)

private theorem sumFinTwo432 (f : Fin 2 → ℝ) : (∑ i, f i) = f 0 + f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  rw [h]
  simp

theorem actualClamp_good432 (t r:ℝ)(hr:0≤r)(ht:r≤t):clamp t r=1:=by
  by_cases h:r=0
  · simp [clamp,h]
  · have hd : (1:ℝ) ≤ t/r := (le_div_iff₀ (lt_of_le_of_ne hr (Ne.symm h))).2 (by simpa using ht)
    simp [clamp,h,min_eq_left hd]

theorem actualCarry_good432 (hr:∀q,0≤D.rc q)(ht:∀q,D.rc q≤D.tc)(hm:∀q,D.maskc q=true):
    carry D=D.coarse:=by
  funext p
  rcases p with ⟨q,i,c⟩
  unfold carry coarseCarry
  by_cases hi:i=0
  · simp [hi,actualClamp_good432 D.tc (D.rc q) (hr q) (ht q)]
  · simp [hi,hm q]

/-- Exact direct fine chord-minus-vector-square term is not omitted. -/
theorem actualFineGoodRow_square432 (p:F)(hp:D.r p≤D.t)(hm:D.mask p=true):
    fineEnergy D p=
      (∑ i:Fin 2,∑ c:Fin 3,(D.fine (p,i,c)-pull D (.inl (p,i,c)))^2)/2+
      (D.cd*(D.r p)^2-(∑c:Fin 3,(D.fine (p,0,c))^2))/2:=by
  have hsq:(∑i:Fin 2,∑c:Fin 3,(D.fine (p,i,c)-pull D (.inl (p,i,c)))^2)=
      (∑i:Fin 2,∑c:Fin 3,(D.fine (p,i,c))^2)-
      2*(∑i:Fin 2,∑c:Fin 3,pull D (.inl (p,i,c))*D.fine (p,i,c))+
      (∑i:Fin 2,∑c:Fin 3,(pull D (.inl (p,i,c)))^2):=by
    simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hsq]
  unfold fineEnergy fineBase clipped
  simp only [if_pos hp,hm,if_true,sumFinTwo432]
  ring

theorem actualNoiseGoodRow_square432 (q:B):
    noiseEnergy D q=
      (∑c:Fin 3,(D.noise (q,c)-pull D (.inr (q,c)))^2)/2+
      (D.κ*(D.n q)^2-(∑c:Fin 3,(D.noise (q,c))^2))/2:=by
  have hsq:(∑c:Fin 3,(D.noise (q,c)-pull D (.inr (q,c)))^2)=
      (∑c:Fin 3,(D.noise (q,c))^2)-
      2*(∑c:Fin 3,pull D (.inr (q,c))*D.noise (q,c))+
      (∑c:Fin 3,(pull D (.inr (q,c)))^2):=by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hsq]
  unfold noiseEnergy noiseBase
  ring

theorem actualCoarseGoodRow_chord432 (q:C)
    (hr:∀q,0≤D.rc q)(ht:∀q,D.rc q≤D.tc)(hm:∀q,D.maskc q=true):
    coarseEnergy D q=
      ((∑c:Fin 3,(D.coarse (q,0,c))^2)-D.cdc*(D.rc q)^2)/2:=by
  unfold coarseEnergy coarseBase clipped
  rw [actualCarry_good432 D hr ht hm]
  simp only [if_pos (ht q),hm q,if_true,sumFinTwo432,pow_two]
  ring

/-- Exact one protected fine row after subtracting its actual affine
vector square. The true difference vector starts degree two by
physical same-copy linearization; the sum vector starts degree one. -/
theorem actualFineGoodRow_affine_difference432 (p:F)(hp:D.r p≤D.t)(hm:D.mask p=true)
    (aff:Fin 2→Fin 3→ℝ):
    fineEnergy D p-(∑i:Fin 2,∑c:Fin 3,(aff i c)^2)/2=
      (∑i:Fin 2,∑c:Fin 3,
        (D.fine (p,i,c)-pull D (.inl (p,i,c))-aff i c)*
        (D.fine (p,i,c)-pull D (.inl (p,i,c))+aff i c))/2+
      (D.cd*(D.r p)^2-(∑c:Fin 3,(D.fine (p,0,c))^2))/2:=by
  rw [actualFineGoodRow_square432 D p hp hm]
  have h:(∑i:Fin 2,∑c:Fin 3,
      (D.fine (p,i,c)-pull D (.inl (p,i,c))-aff i c)*
      (D.fine (p,i,c)-pull D (.inl (p,i,c))+aff i c))=
      (∑i:Fin 2,∑c:Fin 3,(D.fine (p,i,c)-pull D (.inl (p,i,c)))^2)-
      (∑i:Fin 2,∑c:Fin 3,(aff i c)^2):=by
    simp only [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [h]
  ring

/-- Same literal noise row and its affine square. -/
theorem actualNoiseGoodRow_affine_difference432 (q:B)(aff:Fin 3→ℝ):
    noiseEnergy D q-(∑c:Fin 3,(aff c)^2)/2=
      (∑c:Fin 3,(D.noise (q,c)-pull D (.inr (q,c))-aff c)*
        (D.noise (q,c)-pull D (.inr (q,c))+aff c))/2+
      (D.κ*(D.n q)^2-(∑c:Fin 3,(D.noise (q,c))^2))/2:=by
  rw [actualNoiseGoodRow_square432]
  have h:(∑c:Fin 3,(D.noise (q,c)-pull D (.inr (q,c))-aff c)*
      (D.noise (q,c)-pull D (.inr (q,c))+aff c))=
      (∑c:Fin 3,(D.noise (q,c)-pull D (.inr (q,c)))^2)-(∑c:Fin 3,(aff c)^2):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [h]
  ring

/-- Finite actual protected fine row numerical estimate. Six true
entries paid once. d is the true e-v-aff difference, s its sum,
chord the direct residual. β/channel weight multiply once. -/
theorem actualFineGoodRow_affine_abs432 (p:F)(hp:D.r p≤D.t)(hm:D.mask p=true)
    (aff:Fin 2→Fin 3→ℝ)(d s chord:ℝ)(hd:0≤d)(hs:0≤s)
    (hD:∀i c,|D.fine (p,i,c)-pull D (.inl (p,i,c))-aff i c|≤d)
    (hS:∀i c,|D.fine (p,i,c)-pull D (.inl (p,i,c))+aff i c|≤s)
    (hC:|D.cd*(D.r p)^2-(∑c:Fin 3,(D.fine (p,0,c))^2)|≤chord):
    |fineEnergy D p-(∑i:Fin 2,∑c:Fin 3,(aff i c)^2)/2|≤(6*d*s+chord)/2:=by
  rw [actualFineGoodRow_affine_difference432 D p hp hm aff,←add_div,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_add_le _ _).trans (add_le_add ?_ hC)
  calc
    _≤∑i:Fin 2,∑c:Fin 3,
        |(D.fine (p,i,c)-pull D (.inl (p,i,c))-aff i c)*
         (D.fine (p,i,c)-pull D (.inl (p,i,c))+aff i c)|:=by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _≤∑i:Fin 2,∑c:Fin 3,d*s:=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul (hD i c) (hS i c) (abs_nonneg _) hd
    _=6*d*s:=by norm_num [Finset.sum_const,Fintype.card_fin] <;> ring

/-- The same for noise, three true real entries. -/
theorem actualNoiseGoodRow_affine_abs432 (q:B)(aff:Fin 3→ℝ)
    (d s chord:ℝ)(hd:0≤d)(hs:0≤s)
    (hD:∀c,|D.noise (q,c)-pull D (.inr (q,c))-aff c|≤d)
    (hS:∀c,|D.noise (q,c)-pull D (.inr (q,c))+aff c|≤s)
    (hC:|D.κ*(D.n q)^2-(∑c:Fin 3,(D.noise (q,c))^2)|≤chord):
    |noiseEnergy D q-(∑c:Fin 3,(aff c)^2)/2|≤(3*d*s+chord)/2:=by
  rw [actualNoiseGoodRow_affine_difference432 D q aff,←add_div,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_add_le _ _).trans (add_le_add ?_ hC)
  calc
    _≤∑c:Fin 3,|(D.noise (q,c)-pull D (.inr (q,c))-aff c)*
         (D.noise (q,c)-pull D (.inr (q,c))+aff c)|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑c:Fin 3,d*s:=by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul (hD c) (hS c) (abs_nonneg _) hd
    _=3*d*s:=by norm_num [Finset.sum_const,Fintype.card_fin] <;> ring

/-- Literal mismatch row, both color-vector components. The actual
linear cut error comes from the physical adjoint M and fine/noise
linearization, not from an arbitrary globally cancelled scalar. -/
theorem actualMismatchRow_abs432 (q:C)(v res:ℝ)(hv:0≤v)
    (hV:∀i c,|carry D (q,i,c)|≤v)
    (hR:∀i c,|(D.Mᵀ *ᵥ eAll D) (q,i,c)-D.coarse (q,i,c)|≤res):
    |mismatchEnergy D q|≤6*v*res:=by
  unfold mismatchEnergy
  calc
    _≤∑i:Fin 2,∑c:Fin 3,|carry D (q,i,c)*
      ((D.Mᵀ *ᵥ eAll D) (q,i,c)-D.coarse (q,i,c))|:=by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _≤∑i:Fin 2,∑c:Fin 3,v*res:=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul (hV i c) (hR i c) (abs_nonneg _) hv
    _=6*v*res:=by norm_num [Finset.sum_const,Fintype.card_fin] <;> ring

/-- The complete true defect row includes MᵀM and NᵀN together,
never substitutes an ideal isometry at the actual cut. -/
theorem actualDefectRow_abs432 (q:C)(v res:ℝ)(hv:0≤v)
    (hV:∀i c,|carry D (q,i,c)|≤v)
    (hR:∀i c,|((defectMatrix D) *ᵥ carry D) (q,i,c)|≤res):
    |defectEnergy D q|≤3*v*res:=by
  unfold defectEnergy
  rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  calc
    _≤(∑i:Fin 2,∑c:Fin 3,|carry D (q,i,c)*
      ((defectMatrix D *ᵥ carry D) (q,i,c))|)/2:=by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _≤(∑i:Fin 2,∑c:Fin 3,v*res)/2:=by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul (hV i c) (hR i c) (abs_nonneg _) hv
    _=3*v*res:=by norm_num [Finset.sum_const,Fintype.card_fin] <;> ring

theorem actualComplementRow_abs432 (k:K)(res:ℝ)(hr:0≤res)
    (h:|compl D k|≤res):
    |complementEnergy D k|≤res^2/2:=by
  unfold complementEnergy
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) h 2) (by norm_num)

end XuGap.ActualSixPhysicalRows851
