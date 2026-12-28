import XuGap.NativeOverlapGradientSymbol947
import XuGap.MagneticGammaHermitian947
namespace XuGap.NativeOverlapSpinSymbol947
noncomputable section
open scoped BigOperators InnerProductSpace
open Finset XuGap.NativeOverlapGradientSymbol947
open XuGap.MagneticGammaHermitian947 XuGap.MagneticSpin947

def slash (p:Fin 4→ℝ) : Spin→L[ℂ] Spin :=
  ∑ i:Fin 4,(Real.sin (p i):ℂ) • gammaCLM i

theorem slash_apply (p:Fin 4→ℝ) (v:Spin) :
    slash p v=∑ i:Fin 4,(Real.sin (p i):ℂ) • gamma i v := by
  simp [slash,gammaCLM_apply]

theorem slash_hermitian (p:Fin 4→ℝ) (v u:Spin) : ⟪slash p v,u⟫_ℂ=⟪v,slash p u⟫_ℂ := by
  rw [slash_apply,slash_apply,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_smul_left,inner_smul_right,gamma_hermitian]
  have he : (starRingEnd ℂ) (Real.sin (p i):ℂ)=(Real.sin (p i):ℂ) := Complex.conj_ofReal _
  rw [he]

theorem slash_square (p:Fin 4→ℝ) (v:Spin) : slash p (slash p v)=(wilsonS2 p:ℂ) • v := by
  let c (i:Fin 4) := (Real.sin (p i):ℂ)
  let T (i j:Fin 4) := (c i*c j) • gamma i (gamma j v)
  have hA : slash p (slash p v)=∑ i:Fin 4,∑ j:Fin 4,T i j := by
    rw [slash_apply,slash_apply]
    apply Finset.sum_congr rfl
    intro i hi
    change c i • gammaCLM i (∑ j:Fin 4,c j • gamma j v)=_
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [T,map_smul,smul_smul,gammaCLM_apply]
  have hB : (∑ i:Fin 4,∑ j:Fin 4,T i j)+(∑ i:Fin 4,∑ j:Fin 4,T i j)=
      (2:ℂ) • ((wilsonS2 p:ℂ) • v) := by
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
    unfold wilsonS2 c
    push_cast
    rw [smul_smul]
  have hC := congrArg (fun w:Spin=>(1/2:ℂ) • w) hB
  change (1/2:ℂ) • ((∑ i:Fin 4,∑ j:Fin 4,T i j)+(∑ i:Fin 4,∑ j:Fin 4,T i j))=(1/2:ℂ) • ((2:ℂ) • ((wilsonS2 p:ℂ) • v)) at hC
  rw [smul_add,←add_smul,smul_smul,show (1/2:ℂ)+1/2=1 by norm_num,show (1/2:ℂ)*2=1 by norm_num,one_smul,one_smul] at hC
  rw [hA,hC]

/-- The actual mass-one free overlap symbol in the project's gamma
convention (Wilson kinetic piece +i γ·sin). -/
def freeOverlap (p:Fin 4→ℝ) : Spin→L[ℂ] Spin :=
  ((overlapEnergy p:ℝ):ℂ) • ContinuousLinearMap.id ℂ Spin+
    (Complex.I*((2*wilsonOmega p)⁻¹:ℝ)) • slash p

theorem freeOverlap_energy (p:Fin 4→ℝ) (v:Spin) :
    ‖freeOverlap p v‖^2=overlapEnergy p*‖v‖^2 := by
  let a:ℝ:=overlapEnergy p
  let b:ℝ:=(2*wilsonOmega p)⁻¹
  have hω : 0<wilsonOmega p := lt_of_lt_of_le zero_lt_one (wilsonOmega_ge_one p)
  have hw : (wilsonOmega p)^2=(wilsonW p)^2+wilsonS2 p := by
    unfold wilsonOmega
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
  have ha : a=(wilsonOmega p+wilsonW p)/(2*wilsonOmega p) := by
    unfold a overlapEnergy
    rw [show (1:ℝ)+wilsonW p/wilsonOmega p=(wilsonOmega p+wilsonW p)/wilsonOmega p by rw [add_div,div_self hω.ne'],div_div,mul_comm (wilsonOmega p)]
  have hab : a^2+b^2*wilsonS2 p=a := by
    rw [ha]
    unfold b
    calc
      _=((wilsonOmega p+wilsonW p)^2+wilsonS2 p)/(2*wilsonOmega p)^2:=by field_simp
      _=(2*wilsonOmega p*(wilsonOmega p+wilsonW p))/(2*wilsonOmega p)^2:=by congr 1; nlinarith only [hw]
      _=_:=by field_simp; ring
  have hG : ⟪slash p v,slash p v⟫_ℂ=(wilsonS2 p:ℂ)*⟪v,v⟫_ℂ := by
    rw [slash_hermitian,slash_square,inner_smul_right]
  have hcross := slash_hermitian p v v
  have hInner : ⟪freeOverlap p v,freeOverlap p v⟫_ℂ =
      (a:ℂ)*⟪v,v⟫_ℂ := by
    change ⟪(a:ℂ) • v+(Complex.I*(b:ℂ)) • slash p v,
      (a:ℂ) • v+(Complex.I*(b:ℂ)) • slash p v⟫_ℂ=_
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,star_mul,Complex.star_def,
      map_ofNat,map_mul,Complex.conj_ofReal,Complex.conj_I]
    rw [hG,hcross]
    have he : ((a:ℂ)^2+(b:ℂ)^2*(wilsonS2 p:ℂ))=a := by exact_mod_cast hab
    calc
      _=((a:ℂ)^2+(b:ℂ)^2*(wilsonS2 p:ℂ))*⟪v,v⟫_ℂ := by ring_nf; rw [Complex.I_sq]; ring
      _=_:=by rw [he]
  simp only [inner_self_eq_norm_sq_to_K] at hInner
  apply Complex.ofReal_injective
  push_cast
  exact hInner

end
end XuGap.NativeOverlapSpinSymbol947
#print axioms XuGap.NativeOverlapSpinSymbol947.slash_apply
#print axioms XuGap.NativeOverlapSpinSymbol947.slash_hermitian
#print axioms XuGap.NativeOverlapSpinSymbol947.slash_square
#print axioms XuGap.NativeOverlapSpinSymbol947.freeOverlap_energy
