import ActualOldNativeCoarseBoxOwner432

/-! Original exact absolute positive Box and boundary coefficients.
Physical fine row cardinal L^4, column coarse bounded; boundary
row four and coarse column fixed radius-one. Color three
multiplicity occurs once at true coarse transported z. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
local notation "B"=>RegisteredBond M.val

def actualOldNativeFineBoxCoef432(L R:ℕ)(k:ℝ)(p:F)(z:C×Fin 3):ℝ:=by
  classical exact if p∈actualOldNativeRegisteredFineBox432 L R z.1 then k else 0

def actualOldNativeNoiseBoxCoef432(b:B)(z:C×Fin 3):ℝ:=by
  classical exact if b∈actualOldNativeCoarseBoundarySet432 z.1 then 1 else 0

theorem actualOldNativeFineBoxCoefRow432(L R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(k:ℝ)(hk:0≤k)(z:C×Fin 3):
    ∑p:F,|actualOldNativeFineBoxCoef432 L R k p z|≤
      k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4):=by
  classical
  unfold actualOldNativeFineBoxCoef432
  simp only [apply_ite abs,abs_zero,abs_of_nonneg hk,←Finset.sum_filter]
  have he:Finset.univ.filter (fun p:F=>p∈actualOldNativeRegisteredFineBox432 L R z.1)=actualOldNativeRegisteredFineBox432 L R z.1:=by ext;simp
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ hk
  exact_mod_cast actualOldNativeRegisteredFineBoxRowCard432 L R hL hNM z.1

theorem actualOldNativeFineBoxCoefColumn432(L R:ℕ)(k:ℝ)(hk:0≤k)(p:F):
    ∑z:C×Fin 3,|actualOldNativeFineBoxCoef432 L R k p z|≤
      18*k*(2*(R:ℝ)+1)^4:=by
  classical
  have he:(∑z:C×Fin 3,|actualOldNativeFineBoxCoef432 L R k p z|)=
      ∑q:C,if p∈actualOldNativeRegisteredFineBox432 L R q then 3*k else 0:=by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h:p∈actualOldNativeRegisteredFineBox432 L R q <;>
      simp [actualOldNativeFineBoxCoef432,h,hk,Finset.sum_const,nsmul_eq_mul]
  rw [he,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hc:(↑(Finset.univ.filter (fun q:C=>p∈actualOldNativeRegisteredFineBox432 L R q)).card:ℝ)≤6*(2*(R:ℝ)+1)^4:=by
    exact_mod_cast actualOldNativeRegisteredFineBoxColumnCard432 L R p
  have hh:=mul_le_mul_of_nonneg_right hc (show 0≤3*k by positivity)
  nlinarith only [hh]

theorem actualOldNativeBoundaryColumnCard432 (b:B):
    (Finset.univ.filter (fun q:C=>b∈actualOldNativeCoarseBoundarySet432 q)).card≤486:=by
  classical
  let S:=Finset.univ.filter (fun q:C=>b∈actualOldNativeCoarseBoundarySet432 q)
  let H:=actualOldNativeAffectedSiteBall432 1 (toNativeSite b.1)
  let f:↥S→↥H×HistTwo:=fun q=>
    (⟨q.val.1,actualOldNativeAffectedSiteInBall432 1 (toNativeSite b.1) q.val.1
      (actualOldNativeBoundaryAnchorNear432 q.val b (Finset.mem_filter.mp q.property).2)⟩,q.val.2)
  have hf:Function.Injective f:=by
    intro a d he
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x:↥H×HistTwo=>x.1.val) he) (congrArg (fun x:↥H×HistTwo=>x.2) he)
  have hc:=Fintype.card_le_of_injective f hf
  have hH:=actualOldNativeAffectedSiteBallCard432 1 (toNativeSite b.1)
  simp only [Fintype.card_coe,Fintype.card_prod,show Fintype.card HistTwo=6 by decide] at hc
  exact hc.trans (by change H.card*6≤486; change H.card≤(2*1+1)^4 at hH;norm_num at hH;omega)

theorem actualOldNativeNoiseBoxCoefRow432(hm:1<M.val)(z:C×Fin 3):
    ∑b:B,|actualOldNativeNoiseBoxCoef432 b z|≤4:=by
  classical
  unfold actualOldNativeNoiseBoxCoef432
  simp only [apply_ite abs,abs_one,abs_zero,←Finset.sum_filter]
  rw [show Finset.univ.filter (fun b:B=>b∈actualOldNativeCoarseBoundarySet432 z.1)=actualOldNativeCoarseBoundarySet432 z.1 by ext;simp]
  simp [Finset.sum_const,nsmul_eq_mul,actualOldNativeCoarseBoundarySetCard432 hm z.1]

theorem actualOldNativeNoiseBoxCoefColumn432(b:B):
    ∑z:C×Fin 3,|actualOldNativeNoiseBoxCoef432 b z|≤1458:=by
  classical
  have he:(∑z:C×Fin 3,|actualOldNativeNoiseBoxCoef432 b z|)=
      ∑q:C,if b∈actualOldNativeCoarseBoundarySet432 q then (3:ℝ) else 0:=by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h:b∈actualOldNativeCoarseBoundarySet432 q <;>
      simp [actualOldNativeNoiseBoxCoef432,h,Finset.sum_const,nsmul_eq_mul]
  rw [he,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hc:(↑(Finset.univ.filter (fun q:C=>b∈actualOldNativeCoarseBoundarySet432 q)).card:ℝ)≤486:=by
    exact_mod_cast actualOldNativeBoundaryColumnCard432 b
  linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineBoxCoefRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineBoxCoefColumn432
#print axioms Step17Source.Occupied.Marked.actualOldNativeNoiseBoxCoefRow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeNoiseBoxCoefColumn432
