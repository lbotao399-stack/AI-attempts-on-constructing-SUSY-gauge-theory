import OriginalActualAnnularOwnerReserve851
import OriginalActualOwnerEnergyBinding851
import OriginalActualCompulsoryOwnerFinal851
import Mathlib.Analysis.Real.Sqrt

/-! Native owner mask/energy equality and exact channel-weighted
affine slots of actual (11.5). The selected fine/noise affine row
values are their true square-root channel-weighted coordinates;
no extra affine norm or common scalar normalization. -/
namespace XuGap.ActualOwnerNativeAnchorAffineBind851
open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeOwnerRawReserve851
  ActualOwnerEnergyBinding851 ActualAnnularOwnerReserve851 ActualCompulsoryOwnerFinal851
open scoped BigOperators
noncomputable section
variable {Y F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
  {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [DecidableEq F] in
theorem actualRawOwnedNative (own:Y→Bool)(fine:F→Y)(noise:B→Y)(coarse:C→Y)(compl:K→Y):
    rawOwnedEnergy own fine noise coarse compl X.eval =
    rawOwner X (rawOwned own fine) (rawOwned own noise) (rawOwned own coarse) (rawOwned own compl):=rfl

def physicalAffineAnchor (fine:F→Y)(noise:B→Y) : InputRow F B→Y :=
  Sum.elim (fun p=>fine p.1) (fun b=>noise b.1)

def physicalAffineSelected (sf:F→Bool)(sb:B→Bool):InputRow F B→Bool :=
  Sum.elim (fun p=>sf p.1) (fun b=>sb b.1)

def weightedPhysicalAffine (w:ℝ)(af:F→Fin 2→Fin 3→ℝ)(ab:B→Fin 3→ℝ):InputRow F B→ℝ :=
  Sum.elim (fun p=>Real.sqrt w*af p.1 p.2.1 p.2.2) (fun b=>Real.sqrt w*ab b.1 b.2)

omit [DecidableEq F] [DecidableEq C] [Fintype C] [Fintype K] [NeZero n] [NeZero m] in
theorem actualWeightedAffineSum (own:Y→Bool)(fine:F→Y)(noise:B→Y)
    (sf:F→Bool)(sb:B→Bool)(af:F→Fin 2→Fin 3→ℝ)(ab:B→Fin 3→ℝ)
    (w:ℝ)(hw:0≤w):
    negativeAffine own (physicalAffineAnchor fine noise) (physicalAffineSelected sf sb)
      (weightedPhysicalAffine w af ab) =
    -w*(fineAffineSub (rawOwned own fine) af sf + noiseAffineSub (rawOwned own noise) ab sb):=by
  classical
  unfold negativeAffine physicalAffineAnchor physicalAffineSelected weightedPhysicalAffine
    fineAffineSub noiseAffineSub rawOwned
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_filter,mul_pow,Real.sq_sqrt hw]
  have weighted1 (v:Fin 3→ℝ) : (∑ a:Fin 3,-(w*(v a)^2)/2)=
      -w*((∑ a:Fin 3,(v a)^2)/2):=by
    calc
      _=∑ a:Fin 3,(-w/2)*(v a)^2:=by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _=_:=by rw [←Finset.mul_sum]; ring
  have hf:(∑ x:F,∑ i:Fin 2,∑ a:Fin 3,if own (fine x) ∧ sf x then -(w*(af x i a)^2)/2 else 0) =
      -w*(∑ x:F,if own (fine x) then (if sf x then (∑ i:Fin 2,∑ a:Fin 3,(af x i a)^2)/2 else 0) else 0):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases own (fine x) <;> cases sf x <;> simp
    rw [weighted1,weighted1]
    ring
  have hb:(∑ x:B,∑ a:Fin 3,if own (noise x) ∧ sb x then -(w*(ab x a)^2)/2 else 0) =
      -w*(∑ x:B,if own (noise x) then (if sb x then (∑ a:Fin 3,(ab x a)^2)/2 else 0) else 0):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases own (noise x) <;> cases sb x <;> simp
    simpa only [neg_mul] using weighted1 (ab x)
  rw [hf,hb]
  ring

end
end XuGap.ActualOwnerNativeAnchorAffineBind851
#print axioms XuGap.ActualOwnerNativeAnchorAffineBind851.actualRawOwnedNative
#print axioms XuGap.ActualOwnerNativeAnchorAffineBind851.actualWeightedAffineSum
