import Step05ActualNativePriorExpMonomialRadial432

/-! Actual original physical C3/C4 numbered monomial entire
series with a real factorial majorant whose exponent scale is
the sum of the literal physical route lengths plus four links
per curvature. All color constants are complete finite maxima
bounded by the actual finite color sum. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix.Norms.L2Operator

def rawTopPriorColorCap432:ℝ:=(∑a:Fin 3,‖rawTopColorCoeffCLM432 a‖)*‖rawTopLieProjectionCLM432‖

theorem rawTopPriorColorCapNonnegative432:0≤rawTopPriorColorCap432:=by unfold rawTopPriorColorCap432;positivity

theorem rawTopActualCovFaceExpSeries432 {n:ℕ}[NeZero n](A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3)(B:ℝ)(hB:0≤B)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B):
    RawTopExpSeries432 (fun w=>rawTopRealCovFaceValue432 A w x p i j a)
      (fun k=>rawTopPhysicalCovFaceCoeff432 A x p i j k a) rawTopPriorColorCap432
      ((2*(p.length:ℝ)+4)*B):=by
  refine ⟨rawTopPriorColorCapNonnegative432,by positivity,fun w=>rawTopRealCovFaceHasSum432 A w x p i j a,?_⟩
  intro k
  rw [Real.norm_eq_abs]
  apply (rawTopPhysicalCovariantLeafPrice432 A x p i j k a B hB hA).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold rawTopPriorColorCap432
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _=>norm_nonneg (rawTopColorCoeffCLM432 i))
    (Finset.mem_univ a)) (norm_nonneg rawTopLieProjectionCLM432)

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopActualC3RouteLength432(z:Fin 2→LiftVector):ℕ:=
  (rawTopDirectC3Route432 z 0).length+(rawTopDirectC3Route432 z 1).length+(rawTopDirectC3Route432 z 2).length

def rawTopActualC4RouteLength432(z:Fin 3→LiftVector):ℕ:=
  (rawTopDirectC4Route432 z 0).length+(rawTopDirectC4Route432 z 1).length+
    (rawTopDirectC4Route432 z 2).length+(rawTopDirectC4Route432 z 3).length

theorem rawTopActualC3PriorExpSeries432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)
    (B:ℝ)(hB:0≤B)(hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B):
    RawTopExpSeries432 (rawTopActualC3Monomial432 N A x z f c)
      (rawTopDirectC3Coefficient432 N A x z f c) (rawTopPriorColorCap432^3)
      ((2*(rawTopActualC3RouteLength432 z:ℝ)+12)*B):=by
  let F:=fun i=>rawTopActualC3LeafValue432 N A x z f c i
  let L:=fun i:Fin 3=>((2*((rawTopDirectC3Route432 z i).length:ℝ)+4)*B)
  have h(i:Fin 3):RawTopExpSeries432 (F i) (rawTopDirectC3Leaf432 N A x z f c i) rawTopPriorColorCap432 (L i):=
    rawTopActualCovFaceExpSeries432 A x _ _ _ _ B hB hA
  have h3:=rawTopExpSeriesMul432 (rawTopExpSeriesMul432 (h 0) (h 1)) (h 2)
  have he:rawTopActualC3Monomial432 N A x z f c=(F 0*F 1)*F 2:=by
    funext w; simp [rawTopActualC3Monomial432,F,Fin.prod_univ_succ,mul_assoc]
  have hL:L 0+L 1+L 2=(2*(rawTopActualC3RouteLength432 z:ℝ)+12)*B:=by
    dsimp [L,rawTopActualC3RouteLength432];push_cast;ring
  rw [he,←hL,pow_succ,pow_two]
  exact h3

theorem rawTopActualC4PriorExpSeries432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3)
    (B:ℝ)(hB:0≤B)(hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B):
    RawTopExpSeries432 (rawTopActualC4Monomial432 N A x z f c)
      (rawTopDirectC4Coefficient432 N A x z f c) (rawTopPriorColorCap432^4)
      ((2*(rawTopActualC4RouteLength432 z:ℝ)+16)*B):=by
  let F:=fun i=>rawTopActualC4LeafValue432 N A x z f c i
  let L:=fun i:Fin 4=>((2*((rawTopDirectC4Route432 z i).length:ℝ)+4)*B)
  have h(i:Fin 4):RawTopExpSeries432 (F i) (rawTopDirectC4Leaf432 N A x z f c i) rawTopPriorColorCap432 (L i):=
    rawTopActualCovFaceExpSeries432 A x _ _ _ _ B hB hA
  have h4:=rawTopExpSeriesMul432 (rawTopExpSeriesMul432 (rawTopExpSeriesMul432 (h 0) (h 1)) (h 2)) (h 3)
  have he:rawTopActualC4Monomial432 N A x z f c=((F 0*F 1)*F 2)*F 3:=by
    funext w; simp [rawTopActualC4Monomial432,F,Fin.prod_univ_succ,mul_assoc]
  have hL:L 0+L 1+L 2+L 3=(2*(rawTopActualC4RouteLength432 z:ℝ)+16)*B:=by
    dsimp [L,rawTopActualC4RouteLength432];push_cast;ring
  rw [he,←hL,show rawTopPriorColorCap432^4=rawTopPriorColorCap432*rawTopPriorColorCap432*rawTopPriorColorCap432*rawTopPriorColorCap432 by ring]
  exact h4

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualCovFaceExpSeries432
#print axioms Step17Source.Occupied.Marked.rawTopActualC3PriorExpSeries432
#print axioms Step17Source.Occupied.Marked.rawTopActualC4PriorExpSeries432
