import XuGap.NativeSmoothBandGradient947
namespace XuGap.ActualNativeSobolev
noncomputable section
open scoped BigOperators
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierInverse947
open XuGap.NativeFourierGradient947 XuGap.NativeSmoothBandGradient947 XuGap.NativeOverlapGradientSymbol947 XuGap.MagneticSpin947
variable {N:ℕ} [NeZero N]

def freqEnergy (k:Site (N:=N)) : ℝ := 2*wilsonT (centeredMomentum k)

omit [NeZero N] in
theorem freqEnergy_nonneg (k:Site (N:=N)) : 0≤freqEnergy k := by
  unfold freqEnergy
  exact mul_nonneg (by norm_num) (wilsonT_bounds _).1

theorem frequency_energy (v:Site (N:=N)→Spin) :
    (N:ℝ)^4*(∑ μ:Fin 4,∑ x:Site (N:=N),‖forwardDifference v μ x‖^2)=
      ∑ k:Site (N:=N),freqEnergy k*‖transform v k‖^2 := by
  rw [Finset.mul_sum]
  simp_rw [centered_forward_parseval]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  unfold freqEnergy wilsonT
  rw [Finset.mul_sum,Finset.sum_mul]

/-- Finite periodic lattice Sobolev at one native site. The zero
Fourier mode is separated, and the actual inverse symbol sum is the
only purely numerical remaining estimate. -/
theorem sup_from_inverse_symbol (v:Site (N:=N)→Spin) (x:Site (N:=N))
    (C:ℝ) (_hC:0≤C) (hpos:∀ k:Site (N:=N),k≠0 → 0<freqEnergy k)
    (hInv:∑ k∈(Finset.univ:Finset (Site (N:=N))).erase 0,(freqEnergy k)⁻¹≤C*(N:ℝ)^4) :
    ‖v x‖^2≤2*((N:ℝ)^4)⁻¹*(∑ y:Site (N:=N),‖v y‖^2)+
      2*C*(∑ μ:Fin 4,∑ y:Site (N:=N),‖forwardDifference v μ y‖^2) := by
  classical
  let S:Finset (Site (N:=N)):=(Finset.univ:Finset (Site (N:=N))).erase 0
  let B:ℝ:=(N:ℝ)^4
  let W (k:Site (N:=N)) := ‖transform v k‖
  let G:ℝ:=∑ μ:Fin 4,∑ y:Site (N:=N),‖forwardDifference v μ y‖^2
  have hB : 0<B:=pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _
  have hsum : ‖v x‖≤B⁻¹*(W 0+∑ k∈S,W k) := by
    rw [←inverse_transform v x]
    unfold inverseTransform
    rw [norm_smul,norm_inv,norm_pow,Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hB.le)
    have hh : ‖∑ k:Site (N:=N),character k x • transform v k‖≤∑ k:Site (N:=N),W k:=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _=>by rw [norm_smul,character_norm,one_mul])
    exact hh.trans_eq (by unfold S; rw [add_comm]; exact (Finset.sum_erase_add _ _ (Finset.mem_univ (0:Site (N:=N)))).symm)
  have hmean : W 0^2≤B*(∑ y:Site (N:=N),‖v y‖^2) := by
    unfold B
    rw [←transform_parseval]
    exact Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun k=>Real.sqrt (freqEnergy k)⁻¹) (fun k=>Real.sqrt (freqEnergy k)*W k)
  have hprod (k:Site (N:=N)) (hk:k∈S) :
      Real.sqrt (freqEnergy k)⁻¹*(Real.sqrt (freqEnergy k)*W k)=W k := by
    have h := hpos k (Finset.ne_of_mem_erase hk)
    rw [←mul_assoc,Real.sqrt_inv,inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr h),one_mul]
  have hS1 : (∑ k∈S,Real.sqrt (freqEnergy k)⁻¹*(Real.sqrt (freqEnergy k)*W k))=∑ k∈S,W k :=
    Finset.sum_congr rfl hprod
  rw [hS1] at hCS
  simp_rw [Real.sq_sqrt (inv_nonneg.mpr (freqEnergy_nonneg _)),mul_pow,Real.sq_sqrt (freqEnergy_nonneg _)] at hCS
  have hfreq : ∑ k∈S,freqEnergy k*W k^2≤B*G := by
    unfold B G
    rw [frequency_energy]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _=>mul_nonneg (freqEnergy_nonneg _) (sq_nonneg _))
  have hhigh : (∑ k∈S,W k)^2≤C*B^2*G := by
    have hInv' : (∑ k∈S,(freqEnergy k)⁻¹)≤C*B:=hInv
    refine hCS.trans ?_
    exact (mul_le_mul hInv' hfreq (Finset.sum_nonneg fun k _=>mul_nonneg (freqEnergy_nonneg _) (sq_nonneg _)) (by positivity)).trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum 2
  have hsplit : (B⁻¹*(W 0+∑ k∈S,W k))^2≤
      B⁻¹^2*(2*(W 0)^2+2*(∑ k∈S,W k)^2) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (W 0-∑ k∈S,W k)]) (sq_nonneg _)
  change _≤2*B⁻¹*(∑ y:Site (N:=N),‖v y‖^2)+2*C*G
  refine (hsq.trans hsplit).trans ?_
  have ht := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmean (by norm_num : 0≤(2:ℝ)))
    (mul_le_mul_of_nonneg_left hhigh (by norm_num : 0≤(2:ℝ)))) (sq_nonneg B⁻¹)
  refine ht.trans_eq ?_
  field_simp; ring

#print axioms freqEnergy_nonneg
#print axioms frequency_energy
#print axioms sup_from_inverse_symbol
end
end XuGap.ActualNativeSobolev
