import Step05ActualOriginalPhysicalCovFaceDerivative432
import Step05ActualOriginalOrdinaryPriorCoefficientRegression432Rebound

/-! Every individual original inherited C3 and C4 numbered
physical monomial has the true analytic degree3/4 derivatives
used by the direct prior bank. The full weighted source sum is
separate; this proves the actual per-label semantic read. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopActualC3LeafValue432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(i:Fin 3)(w:ℝ):ℝ:=
  rawTopRealCovFaceValue432 A w x (rawTopDirectC3Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)

def rawTopActualC4LeafValue432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3)(i:Fin 4)(w:ℝ):ℝ:=
  rawTopRealCovFaceValue432 A w x (rawTopDirectC4Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)

def rawTopActualC3Monomial432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(w:ℝ):ℝ:=
  ∏i:Fin 3,rawTopActualC3LeafValue432 N A x z f c i w

def rawTopActualC4Monomial432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3)(w:ℝ):ℝ:=
  ∏i:Fin 4,rawTopActualC4LeafValue432 N A x z f c i w

theorem rawTopActualC3MonomialTaylor432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)
    (B:ℝ)(hB:0≤B)(hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(k:ℕ):
    rawTopNormalizedTaylor432 (rawTopActualC3Monomial432 N A x z f c) k=
      rawTopDirectC3Coefficient432 N A x z f c k:=by
  let F:=fun i=>rawTopActualC3LeafValue432 N A x z f c i
  have hF(i:Fin 3):AnalyticAt ℝ (F i) 0:=rawTopActualCovFaceAnalytic432 A x _ _ _ _ B hB hA
  have hd(i:Fin 3)(l:ℕ):rawTopNormalizedTaylor432 (F i) l=rawTopDirectC3Leaf432 N A x z f c i l:=
    rawTopActualCovFaceDerivative432 A x _ _ _ _ B hB hA l
  have he:rawTopActualC3Monomial432 N A x z f c=(F 0*F 1)*F 2:=by
    funext w
    simp [rawTopActualC3Monomial432,F,Fin.prod_univ_succ,mul_assoc]
  rw [he,rawTopNormalizedTaylorProduct432 _ _ k ((hF 0).mul (hF 1)).contDiffAt (hF 2).contDiffAt]
  simp_rw [rawTopNormalizedTaylorProduct432 _ _ _ (hF 0).contDiffAt (hF 1).contDiffAt,hd]
  rfl

theorem rawTopActualC4MonomialTaylor432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3)
    (B:ℝ)(hB:0≤B)(hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(k:ℕ):
    rawTopNormalizedTaylor432 (rawTopActualC4Monomial432 N A x z f c) k=
      rawTopDirectC4Coefficient432 N A x z f c k:=by
  let F:=fun i=>rawTopActualC4LeafValue432 N A x z f c i
  have hF(i:Fin 4):AnalyticAt ℝ (F i) 0:=rawTopActualCovFaceAnalytic432 A x _ _ _ _ B hB hA
  have hd(i:Fin 4)(l:ℕ):rawTopNormalizedTaylor432 (F i) l=rawTopDirectC4Leaf432 N A x z f c i l:=
    rawTopActualCovFaceDerivative432 A x _ _ _ _ B hB hA l
  have he:rawTopActualC4Monomial432 N A x z f c=((F 0*F 1)*F 2)*F 3:=by
    funext w
    simp [rawTopActualC4Monomial432,F,Fin.prod_univ_succ,mul_assoc]
  rw [he,rawTopNormalizedTaylorProduct432 _ _ k (((hF 0).mul (hF 1)).mul (hF 2)).contDiffAt (hF 3).contDiffAt]
  simp_rw [rawTopNormalizedTaylorProduct432 _ _ _ ((hF 0).mul (hF 1)).contDiffAt (hF 2).contDiffAt,
    rawTopNormalizedTaylorProduct432 _ _ _ (hF 0).contDiffAt (hF 1).contDiffAt,hd]
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualC3MonomialTaylor432
#print axioms Step17Source.Occupied.Marked.rawTopActualC4MonomialTaylor432
