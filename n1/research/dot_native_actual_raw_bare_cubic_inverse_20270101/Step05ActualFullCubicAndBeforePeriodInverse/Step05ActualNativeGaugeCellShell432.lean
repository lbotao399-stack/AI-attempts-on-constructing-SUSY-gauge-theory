import Step05ActualNativeRfineWeighted432
import ActualOldUncutPhysicalCellEquivCore432
import ActualOldNativeInverseShellUnified432

/-! Literal gauge slot fibre: L^4 residues and three colors at
each actual centered coarse cell. The original periodic shell
estimate therefore controls the full physical gauge roster
without replacing it by distinct anchors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeInverseShell851 XuGap.ActualCenteredCellLabelCount851
open scoped Matrix BigOperators
variable (N M:ℕ+)
local instance gShellN:NeZero N.val:=⟨N.ne_zero⟩
local instance gShellM:NeZero M.val:=⟨M.ne_zero⟩
local instance gShellMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "K" => RawTopOriginalGaugeSite432 N

theorem rawTopNativeGaugeCellShell432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(η:ℝ)(hη:0<η)(z:NativeSite M.val):
    ∑q:K,Real.exp (-η*dist z (rawTopNativeFineGaugeAnchor432 N M L q))≤
      3*(L:ℝ)^4*nativeShellConstant η:=by
  classical
  let E:=Equiv.prodCongr (actualOldUncutPhysicalCellEquiv432 L hL hNM) (Equiv.refl (Fin 3))
  let f:=fun y:Site M.val=>Real.exp (-η*dist z (toNativeSite y))
  have hf(q:K):Real.exp (-η*dist z (rawTopNativeFineGaugeAnchor432 N M L q))=f (E q).1.1:=by
    unfold E f rawTopNativeFineGaugeAnchor432
    change _=Real.exp (-η*dist z (toNativeSite ((actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent (m:=M.val) L q.1))))
    change _=Real.exp (-η*dist z ((actualOldNativeSiteEquiv432 M) ((actualOldNativeSiteEquiv432 M).symm (nativeCenteredParent (m:=M.val) L q.1))))
    rw [Equiv.apply_symm_apply]
  have hsum:(∑q:K,Real.exp (-η*dist z (rawTopNativeFineGaugeAnchor432 N M L q)))=
      ∑x:(Site M.val×MidResidue L)×Fin 3,f x.1.1:=
    Fintype.sum_equiv E _ _ hf
  have hCoarse:(∑y:Site M.val,f y)≤nativeShellConstant η:=by
    have he:(∑y:Site M.val,f y)=∑y:NativeSite M.val,Real.exp (-η*dist z y):=
      Fintype.sum_equiv (actualOldNativeSiteEquiv432 M) _ _ (fun _=>rfl)
    rw [he]
    exact actualNativeShellSum (G:=NativeSite M.val) (fun x=>x) (fun _=>(0,0))
      (fun x y h=>congrArg Prod.fst h) z η hη
  have hc:(Fintype.card (MidResidue L):ℝ)=(L:ℝ)^4:=by
    unfold MidResidue
    simp [Fintype.card_pi]
  have he:(∑x:(Site M.val×MidResidue L)×Fin 3,f x.1.1)=
      3*(L:ℝ)^4*(∑y:Site M.val,f y):=by
    simp only [Fintype.sum_prod_type]
    have hColor(x:Site M.val):
        (∑c:Fin 3,f x)=3*f x:=by simp [Finset.sum_const,nsmul_eq_mul]
    simp_rw [hColor]
    have hRes(x:Site M.val):(∑r:MidResidue L,3*f x)=((L:ℝ)^4)*(3*f x):=by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hc]
    simp_rw [hRes]
    simp_rw [show ∀x:ℝ,(L:ℝ)^4*(3*x)=3*(L:ℝ)^4*x by intro x;ring,←Finset.mul_sum]

  rw [hsum,he]
  exact mul_le_mul_of_nonneg_left hCoarse (by positivity)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeCellShell432
