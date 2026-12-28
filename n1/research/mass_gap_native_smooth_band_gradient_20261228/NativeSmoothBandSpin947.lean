import XuGap.NativeOverlapSpinSymbol947
namespace XuGap.NativeSmoothBandSpin947
noncomputable section
open scoped BigOperators InnerProductSpace
open Finset XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.NativeOverlapGradientSymbol947

def realSlash (p:Fin 4→ℝ) : Spin→L[ℂ] Spin :=
  ∑ i:Fin 4,(p i:ℂ) • gammaCLM i

theorem realSlash_apply (p:Fin 4→ℝ) (v:Spin) :
    realSlash p v=∑ i:Fin 4,(p i:ℂ) • gamma i v := by
  simp [realSlash,gammaCLM_apply]

theorem realSlash_hermitian (p:Fin 4→ℝ) (v u:Spin) : ⟪realSlash p v,u⟫_ℂ=⟪v,realSlash p u⟫_ℂ := by
  rw [realSlash_apply,realSlash_apply,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_smul_left,inner_smul_right,gamma_hermitian]
  have he : (starRingEnd ℂ) (p i:ℂ)=(p i:ℂ) := Complex.conj_ofReal _
  rw [he]

theorem realSlash_square (p:Fin 4→ℝ) (v:Spin) : realSlash p (realSlash p v)=((∑ i:Fin 4,(p i)^2:ℝ):ℂ) • v := by
  let c (i:Fin 4) := (p i:ℂ)
  let T (i j:Fin 4) := (c i*c j) • gamma i (gamma j v)
  have hA : realSlash p (realSlash p v)=∑ i:Fin 4,∑ j:Fin 4,T i j := by
    rw [realSlash_apply,realSlash_apply]
    apply Finset.sum_congr rfl
    intro i hi
    change c i • gammaCLM i (∑ j:Fin 4,c j • gamma j v)=_
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [T,map_smul,smul_smul,gammaCLM_apply]
  have hB : (∑ i:Fin 4,∑ j:Fin 4,T i j)+(∑ i:Fin 4,∑ j:Fin 4,T i j)=
      (2:ℂ) • (((∑ i:Fin 4,(p i)^2:ℝ):ℂ) • v) := by
    nth_rw 2 [Finset.sum_comm]
    rw [←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib]
    have hPT (i j:Fin 4) : T i j+T j i=if i=j then (2*c i^2) • v else 0 := by
      unfold T
      rw [mul_comm (c j) (c i),←smul_add,spin_clifford]
      by_cases h:i=j
      · subst j; simp [pow_two,smul_smul,mul_comm]
      · simp [h]
    simp_rw [hPT]
    simp only [Finset.sum_ite_eq,mem_univ,ite_true,←Finset.sum_smul,←Finset.mul_sum]
    unfold c
    push_cast
    rw [smul_smul]
  have hC := congrArg (fun w:Spin=>(1/2:ℂ) • w) hB
  change (1/2:ℂ) • ((∑ i:Fin 4,∑ j:Fin 4,T i j)+(∑ i:Fin 4,∑ j:Fin 4,T i j))=(1/2:ℂ) • ((2:ℂ) • (((∑ i:Fin 4,(p i)^2:ℝ):ℂ) • v)) at hC
  rw [smul_add,←add_smul,smul_smul,show (1/2:ℂ)+1/2=1 by norm_num,show (1/2:ℂ)*2=1 by norm_num,one_smul,one_smul] at hC
  rw [hA,hC]


def realGraphSize (v:Fin 4→ℝ) : ℝ := ∑ i:Fin 4,(v i)^2
def graphEnergy (v:Fin 4→ℝ) : ℝ := (1+realGraphSize v)⁻¹
def graphOverlap (v:Fin 4→ℝ) : Spin→L[ℂ]Spin :=
  ((graphEnergy v:ℝ):ℂ) • ContinuousLinearMap.id ℂ Spin+
    (Complex.I*((graphEnergy v:ℝ):ℂ)) • realSlash v

/-- Exact occupied-band graph symbol (Bands (3)), not a bare Wilson
surrogate. On the nonzero momentum graph this is D_M obtained from
(1+Gamma(2P_M-1))/2. -/
theorem graphOverlap_energy (r:Fin 4→ℝ) (v:Spin) :
    ‖graphOverlap r v‖^2=graphEnergy r*‖v‖^2 := by
  let a:ℝ:=graphEnergy r
  have hS : 0≤realGraphSize r:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have ha : a^2+a^2*realGraphSize r=a := by
    unfold a graphEnergy
    field_simp; ring
  have hG : ⟪realSlash r v,realSlash r v⟫_ℂ=(realGraphSize r:ℂ)*⟪v,v⟫_ℂ := by
    rw [realSlash_hermitian,realSlash_square,inner_smul_right]
    rfl
  have hcross := realSlash_hermitian r v v
  have hInner : ⟪graphOverlap r v,graphOverlap r v⟫_ℂ =
      (a:ℂ)*⟪v,v⟫_ℂ := by
    change ⟪(a:ℂ) • v+(Complex.I*(a:ℂ)) • realSlash r v,
      (a:ℂ) • v+(Complex.I*(a:ℂ)) • realSlash r v⟫_ℂ=_
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,star_mul,Complex.star_def,
      map_ofNat,map_mul,Complex.conj_ofReal,Complex.conj_I]
    rw [hG,hcross]
    have he : ((a:ℂ)^2+(a:ℂ)^2*(realGraphSize r:ℂ))=a := by exact_mod_cast ha
    calc
      _=((a:ℂ)^2+(a:ℂ)^2*(realGraphSize r:ℂ))*⟪v,v⟫_ℂ := by ring_nf; rw [Complex.I_sq]; ring
      _=_:=by rw [he]
  simp only [inner_self_eq_norm_sq_to_K] at hInner
  apply Complex.ofReal_injective
  push_cast
  exact hInner

theorem graphEnergy_gradient (p r:Fin 4→ℝ) (C:ℝ) (hC:0≤C)
    (hp:∀ i,|p i|≤Real.pi) (hp0:‖p‖≠0) (hr:∀ i,|r i|≤C/‖p‖) :
    2*wilsonT p≤(16*Real.pi^2+16*C^2)*graphEnergy r := by
  have hp' : 0<‖p‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
  have hpBound : ‖p‖≤Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr (fun i=>hp i)
  have hT (i:Fin 4) : 2*(1-Real.cos (p i))≤‖p‖^2 := by
    have h:=Real.abs_sin_le_abs (x:=p i/2)
    have hsq : (Real.sin (p i/2))^2≤(p i/2)^2 := sq_le_sq.mpr h
    have hh : (p i)^2≤‖p‖^2 := sq_le_sq.mpr (by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg p)] using
      (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mp le_rfl i)
    have he := Real.cos_two_mul (p i/2)
    rw [show 2*(p i/2)=p i by ring] at he
    nlinarith [Real.sin_sq_add_cos_sq (p i/2)]
  have hT' : 2*wilsonT p≤4*‖p‖^2 := by
    unfold wilsonT wilsonZ
    rw [Finset.mul_sum]
    calc
      _≤∑ i:Fin 4,‖p‖^2:=Finset.sum_le_sum (fun i _=>hT i)
      _=_:=by simp
  have hrSq : realGraphSize r≤4*(C/‖p‖)^2 := by
    unfold realGraphSize
    calc
      _≤∑ i:Fin 4,(C/‖p‖)^2:=Finset.sum_le_sum (fun i _=>sq_le_sq.mpr (by simpa [abs_of_nonneg (div_nonneg hC hp'.le)] using hr i))
      _=_:=by simp
  have hs : 0≤realGraphSize r:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_right hT' (show 0≤1+realGraphSize r by positivity)
  have hh := mul_le_mul_of_nonneg_left hrSq (show 0≤4*‖p‖^2 by positivity)
  have heq : 4*‖p‖^2*(4*(C/‖p‖)^2)=16*C^2 := by field_simp; ring
  rw [heq] at hh
  have hp2 : ‖p‖^2≤Real.pi^2:=pow_le_pow_left₀ (norm_nonneg _) hpBound 2
  unfold graphEnergy
  apply (le_div_iff₀ (show 0<1+realGraphSize r by positivity)).mpr
  nlinarith only [ht,hh,hp2]

end
end XuGap.NativeSmoothBandSpin947
#print axioms XuGap.NativeSmoothBandSpin947.realSlash_apply
#print axioms XuGap.NativeSmoothBandSpin947.realSlash_hermitian
#print axioms XuGap.NativeSmoothBandSpin947.realSlash_square
#print axioms XuGap.NativeSmoothBandSpin947.graphOverlap_energy
#print axioms XuGap.NativeSmoothBandSpin947.graphEnergy_gradient
