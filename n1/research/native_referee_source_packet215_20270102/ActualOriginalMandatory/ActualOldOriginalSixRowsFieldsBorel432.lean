import OriginalActualEnergyOccurrence851
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
namespace XuGap.ActualSixPhysicalRows851
open ActualEnergyOccurrence851 MeasureTheory Matrix
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {Z F B C K:Type}[MeasurableSpace Z][Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
variable (D:Z→Rows F B C K)

/-- Borel of the literal physical row entries, including the original
failed/positive masks. No measurability assigned to an evaluated energy
independently of these entries. -/
structure ActualRowsFieldsBorel432 : Prop where
  cd:Measurable (fun z=>(D z).cd)
  bf:Measurable (fun z=>(D z).bf)
  t:Measurable (fun z=>(D z).t)
  κ:Measurable (fun z=>(D z).κ)
  cdc:Measurable (fun z=>(D z).cdc)
  bc:Measurable (fun z=>(D z).bc)
  tc:Measurable (fun z=>(D z).tc)
  r:∀p,Measurable (fun z=>(D z).r p)
  n:∀p,Measurable (fun z=>(D z).n p)
  rc:∀p,Measurable (fun z=>(D z).rc p)
  mask:∀p,MeasurableSet {z|(D z).mask p=true}
  maskc:∀p,MeasurableSet {z|(D z).maskc p=true}
  fine:∀p,Measurable (fun z=>(D z).fine p)
  noise:∀p,Measurable (fun z=>(D z).noise p)
  coarse:∀p,Measurable (fun z=>(D z).coarse p)
  M:∀p q,Measurable (fun z=>(D z).M p q)
  N:∀p q,Measurable (fun z=>(D z).N p q)

variable (hD:ActualRowsFieldsBorel432 D)

theorem actualRowsClippedBorel432(c b t r:Z→ℝ)
    (hc:Measurable c)(hb:Measurable b)(ht:Measurable t)(hr:Measurable r):
    Measurable (fun z=>clipped (c z) (b z) (t z) (r z)):=by
  classical
  unfold clipped
  exact ((hc.mul (hr.pow_const 2)).div_const 2).piecewise (measurableSet_le hr ht) ((hb.mul ht).mul hr)

theorem actualRowsClampBorel432(t r:Z→ℝ)(ht:Measurable t)(hr:Measurable r):
    Measurable (fun z=>clamp (t z) (r z)):=by
  classical
  unfold clamp
  exact measurable_const.piecewise (measurableSet_eq_fun hr measurable_const)
    (measurable_const.min (ht.div hr))

include hD

theorem actualRowsCarryBorel432(p:CC C):Measurable (fun z=>carry (D z) p):=by
  classical
  by_cases h:p.2.1=0
  · simp only [carry,coarseCarry,h,if_true]
    exact (actualRowsClampBorel432 _ _ hD.tc (hD.rc p.1)).mul (hD.coarse p)
  · simp only [carry,coarseCarry,h,if_false]
    exact (hD.coarse p).piecewise (hD.maskc p.1) measurable_const

theorem actualRowsPullBorel432(p:InputRow F B):Measurable (fun z=>pull (D z) p):=by
  unfold pull Matrix.mulVec dotProduct
  exact Finset.measurable_fun_sum _ (fun q _=>(hD.M p q).mul (actualRowsCarryBorel432 D hD q))

theorem actualRowsComplBorel432(k:K):Measurable (fun z=>compl (D z) k):=by
  unfold compl Matrix.mulVec dotProduct
  exact Finset.measurable_fun_sum _ (fun q _=>(hD.N k q).mul (actualRowsCarryBorel432 D hD q))

theorem actualRowsFineBaseBorel432(p:F):Measurable (fun z=>fineBase (D z) p):=by
  classical
  unfold fineBase
  exact (actualRowsClippedBorel432 _ _ _ _ hD.cd hD.bf hD.t (hD.r p)).add
    (((Finset.measurable_fun_sum _ (fun a _=>(hD.fine (p,1,a)).pow_const 2)).div_const 2).piecewise
      (hD.mask p) measurable_const)

theorem actualRowsCoarseBaseBorel432(p:C):Measurable (fun z=>coarseBase (D z) p):=by
  classical
  unfold coarseBase
  exact (actualRowsClippedBorel432 _ _ _ _ hD.cdc hD.bc hD.tc (hD.rc p)).add
    (((Finset.measurable_fun_sum _ (fun a _=>(hD.coarse (p,1,a)).pow_const 2)).div_const 2).piecewise
      (hD.maskc p) measurable_const)

theorem actualRowsNoiseBaseBorel432(p:B):Measurable (fun z=>noiseBase (D z) p):=
  (hD.κ.mul ((hD.n p).pow_const 2)).div_const 2

theorem actualRowsEAllBorel432(p:InputRow F B):Measurable (fun z=>eAll (D z) p):=by
  cases p with
  | inl p=>exact hD.fine p
  | inr p=>exact hD.noise p

theorem actualRowsDefectMatrixBorel432(a b:CC C):Measurable (fun z=>defectMatrix (D z) a b):=by
  unfold defectMatrix
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact (measurable_const.sub (Finset.measurable_fun_sum _ (fun p _=>(hD.M p a).mul (hD.M p b)))).sub
    (Finset.measurable_fun_sum _ (fun p _=>(hD.N p a).mul (hD.N p b)))

theorem actualRowsRawValueBorel432(r:RawRow F B C K):Measurable (fun z=>rawValue (D z) r):=by
  rcases r with p|b|q|q|k|q
  · unfold rawValue fineEnergy
    exact ((actualRowsFineBaseBorel432 D hD p).sub
      (Finset.measurable_fun_sum _ (fun i _=>Finset.measurable_fun_sum _ (fun a _=>
        (actualRowsPullBorel432 D hD (.inl (p,i,a))).mul (hD.fine (p,i,a)))))).add
      ((Finset.measurable_fun_sum _ (fun i _=>Finset.measurable_fun_sum _
        (fun a _=>(actualRowsPullBorel432 D hD (.inl (p,i,a))).pow_const 2))).div_const 2)
  · unfold rawValue noiseEnergy
    exact ((actualRowsNoiseBaseBorel432 D hD b).sub
      (Finset.measurable_fun_sum _ (fun a _=>(actualRowsPullBorel432 D hD (.inr (b,a))).mul (hD.noise (b,a))))).add
      ((Finset.measurable_fun_sum _ (fun a _=>(actualRowsPullBorel432 D hD (.inr (b,a))).pow_const 2)).div_const 2)
  · unfold rawValue coarseEnergy
    exact ((Finset.measurable_fun_sum _ (fun i _=>Finset.measurable_fun_sum _
      (fun a _=>(actualRowsCarryBorel432 D hD (q,i,a)).mul (hD.coarse (q,i,a))))).sub
      ((Finset.measurable_fun_sum _ (fun i _=>Finset.measurable_fun_sum _
        (fun a _=>(actualRowsCarryBorel432 D hD (q,i,a)).pow_const 2))).div_const 2)).sub
      (actualRowsCoarseBaseBorel432 D hD q)

  · unfold rawValue mismatchEnergy Matrix.mulVec dotProduct
    simp only [Matrix.transpose_apply]
    apply Finset.measurable_fun_sum _
    intro i _
    apply Finset.measurable_fun_sum _
    intro a _
    apply (actualRowsCarryBorel432 D hD (q,i,a)).mul
    apply Measurable.sub
    · exact Finset.measurable_fun_sum _ (fun p _=>(hD.M p (q,i,a)).mul (actualRowsEAllBorel432 D hD p))
    · exact hD.coarse (q,i,a)
  · exact ((actualRowsComplBorel432 D hD k).pow_const 2).div_const 2
  · unfold rawValue defectEnergy Matrix.mulVec dotProduct
    apply Measurable.div_const
    apply Finset.measurable_fun_sum _
    intro i _
    apply Finset.measurable_fun_sum _
    intro a _
    apply (actualRowsCarryBorel432 D hD (q,i,a)).mul
    exact Finset.measurable_fun_sum _ (fun p _=>
      (actualRowsDefectMatrixBorel432 D hD (q,i,a) p).mul (actualRowsCarryBorel432 D hD p))
#print axioms actualRowsRawValueBorel432
end
end XuGap.ActualSixPhysicalRows851
