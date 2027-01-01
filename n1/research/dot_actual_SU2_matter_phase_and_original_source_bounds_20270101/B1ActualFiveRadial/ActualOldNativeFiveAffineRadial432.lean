import Mathlib.Tactic
/-! Literal Five §1 degree 0 and degree 1 closed radial curvature
unit-edge integrals. Four oriented faces centered at the assigned
lift give the actual affine curvature at the root, and centered
difference gives its exact first jet. No nonlinear lattice Bianchi
claim or mesh approximation. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
abbrev FiveLiftPos432:=Fin 4→ℝ
abbrev FiveConstantCurv432:=Fin 4→Fin 4→ℝ
abbrev FiveAffineCurv432:=Fin 4→Fin 4→Fin 4→ℝ

def actualFiveLiftStep432(j:Fin 4):FiveLiftPos432:=fun i=>if i=j then 1 else 0

def actualFiveAffineRadialEdge432(B:FiveConstantCurv432)(T:FiveAffineCurv432)
    (z:FiveLiftPos432)(μ:Fin 4):ℝ:=
  (1/2:ℝ)*∑ρ,z ρ*B ρ μ+
  (1/3:ℝ)*∑ρ:Fin 4,∑σ:Fin 4,
    z ρ*(z σ+(if σ=μ then (1/2:ℝ) else 0))*T σ ρ μ

theorem actualFiveAffineRadialShift432(B:FiveConstantCurv432)(T:FiveAffineCurv432)
    (z:FiveLiftPos432)(μ ν:Fin 4):
    actualFiveAffineRadialEdge432 B T (z+actualFiveLiftStep432 μ) ν-
      actualFiveAffineRadialEdge432 B T z ν=
    (1/2:ℝ)*B μ ν+
      (1/3:ℝ)*((∑σ:Fin 4,(z σ+(if σ=ν then (1/2:ℝ) else 0))*T σ μ ν)+
        (∑ρ:Fin 4,z ρ*T μ ρ ν)+T μ μ ν):=by
  classical
  unfold actualFiveAffineRadialEdge432 actualFiveLiftStep432
  simp only [Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,
    one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have H : (∑ x:Fin 4, ∑ y:Fin 4, if x=μ then z y*T y x ν else 0) = ∑ y:Fin 4,z y*T y μ ν := by
    rw [Finset.sum_comm]
    simp
  rw [H]
  ring

def actualFiveAffineRadialFace432(B:FiveConstantCurv432)(T:FiveAffineCurv432)
    (z:FiveLiftPos432)(μ ν:Fin 4):ℝ:=
  actualFiveAffineRadialEdge432 B T z μ+
  actualFiveAffineRadialEdge432 B T (z+actualFiveLiftStep432 μ) ν-
  actualFiveAffineRadialEdge432 B T (z+actualFiveLiftStep432 ν) μ-
  actualFiveAffineRadialEdge432 B T z ν

theorem actualFiveAffineRadialFaceEq432(B:FiveConstantCurv432)(T:FiveAffineCurv432)
    (hB:∀i j,B i j= -B j i)
    (hT:∀s i j,T s i j= -T s j i)
    (hclosed:∀i j k,T i j k+T j k i+T k i j=0)
    (z:FiveLiftPos432)(μ ν:Fin 4):
    actualFiveAffineRadialFace432 B T z μ ν=
      B μ ν+∑σ:Fin 4,(z σ+(if σ=μ then (1/2:ℝ) else 0)+
        (if σ=ν then (1/2:ℝ) else 0))*T σ μ ν:=by
  classical
  unfold actualFiveAffineRadialFace432
  rw [show actualFiveAffineRadialEdge432 B T z μ+
      actualFiveAffineRadialEdge432 B T (z+actualFiveLiftStep432 μ) ν-
      actualFiveAffineRadialEdge432 B T (z+actualFiveLiftStep432 ν) μ-
      actualFiveAffineRadialEdge432 B T z ν=
    (actualFiveAffineRadialEdge432 B T (z+actualFiveLiftStep432 μ) ν-actualFiveAffineRadialEdge432 B T z ν)-
    (actualFiveAffineRadialEdge432 B T (z+actualFiveLiftStep432 ν) μ-actualFiveAffineRadialEdge432 B T z μ) by ring]
  rw [actualFiveAffineRadialShift432,actualFiveAffineRadialShift432]
  have hd(s:Fin 4):T μ s ν-T ν s μ=T s μ ν:=by
    linarith [hclosed μ s ν,hT s ν μ,hT ν μ s]
  have hsum:(∑s:Fin 4,z s*T μ s ν)-(∑s:Fin 4,z s*T ν s μ)=
      ∑s:Fin 4,z s*T s μ ν:=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [←mul_sub,hd]
  have hswap:(∑s:Fin 4,z s*T s ν μ)= -(∑s:Fin 4,z s*T s μ ν):=by
    simp_rw [hT _ ν μ,mul_neg,Finset.sum_neg_distrib]
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  rw [hswap,hB ν μ,hT μ ν μ,hT ν ν μ]
  linarith only [hsum]

def actualFiveAffineRadialClover432(B:FiveConstantCurv432)(T:FiveAffineCurv432)
    (z:FiveLiftPos432)(μ ν:Fin 4):ℝ:=
  (1/4:ℝ)*(actualFiveAffineRadialFace432 B T z μ ν+
    actualFiveAffineRadialFace432 B T (z-actualFiveLiftStep432 μ) μ ν+
    actualFiveAffineRadialFace432 B T (z-actualFiveLiftStep432 ν) μ ν+
    actualFiveAffineRadialFace432 B T (z-actualFiveLiftStep432 μ-actualFiveLiftStep432 ν) μ ν)

theorem actualFiveAffineRadialCloverEq432(B:FiveConstantCurv432)(T:FiveAffineCurv432)
    (hB:∀i j,B i j= -B j i)(hT:∀s i j,T s i j= -T s j i)
    (hclosed:∀i j k,T i j k+T j k i+T k i j=0)
    (z:FiveLiftPos432)(μ ν:Fin 4):
    actualFiveAffineRadialClover432 B T z μ ν=
      B μ ν+∑σ,z σ*T σ μ ν:=by
  classical
  unfold actualFiveAffineRadialClover432
  simp_rw [actualFiveAffineRadialFaceEq432 B T hB hT hclosed]
  unfold actualFiveLiftStep432
  simp only [Pi.sub_apply,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_mul,mul_zero,zero_mul,
    one_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

theorem actualFiveAffineRadialCloverDifference432(B:FiveConstantCurv432)(T:FiveAffineCurv432)
    (hB:∀i j,B i j= -B j i)(hT:∀s i j,T s i j= -T s j i)
    (hclosed:∀i j k,T i j k+T j k i+T k i j=0)
    (z:FiveLiftPos432)(μ ν k:Fin 4):
    (actualFiveAffineRadialClover432 B T (z+actualFiveLiftStep432 k) μ ν-
      actualFiveAffineRadialClover432 B T (z-actualFiveLiftStep432 k) μ ν)/2=T k μ ν:=by
  classical
  simp_rw [actualFiveAffineRadialCloverEq432 B T hB hT hclosed]
  unfold actualFiveLiftStep432
  simp only [Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ite_mul,mul_zero,zero_mul,one_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFiveAffineRadialFaceEq432
#print axioms Step17Source.Occupied.Marked.actualFiveAffineRadialCloverEq432
#print axioms Step17Source.Occupied.Marked.actualFiveAffineRadialCloverDifference432
