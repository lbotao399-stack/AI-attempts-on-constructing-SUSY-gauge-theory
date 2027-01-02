import Step05ActualNativePriorQuarticRootedMass432
import Step05ActualNativePriorLeadingCoverSum432

/-! Sum the three actual coefficient-two placements of the inherited
C3 monomial, each preserving the numbered four marks. Both root and
pin masses are paid by the single actual previous C3 bank width. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance quarticCoverMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "X"=>Site N.val

def rawTopNativePriorQuarticUniformLeafCap432(η:ℝ):ℝ:=
  1+∑c:Fin 3,(rawTopNativeJetTensorCap432 1 c*rawTopNativeJetPolyCap432 1 η+
               rawTopNativeJetTensorCap432 2 c*rawTopNativeJetPolyCap432 2 η)*Real.exp (2*η)

theorem rawTopNativePriorQuarticUniformLeafCapBound432(η:ℝ)(hη:0<η)(j i:Fin 3)(c:Fin 3):
    rawTopNativeJetTensorCap432 (rawTopNativePriorQuarticLeafDegree432 j i) c*
      rawTopNativeJetPolyCap432 (rawTopNativePriorQuarticLeafDegree432 j i) η*Real.exp (2*η)≤
      rawTopNativePriorQuarticUniformLeafCap432 η:=by
  unfold rawTopNativePriorQuarticUniformLeafCap432 rawTopNativePriorQuarticLeafDegree432
  have h:=Finset.single_le_sum (f:=fun c:Fin 3=>(rawTopNativeJetTensorCap432 1 c*rawTopNativeJetPolyCap432 1 η+
      rawTopNativeJetTensorCap432 2 c*rawTopNativeJetPolyCap432 2 η)*Real.exp (2*η))
    (fun _ _=>by unfold rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity)
    (Finset.mem_univ c)
  have h1:0≤rawTopNativeJetTensorCap432 1 c*rawTopNativeJetPolyCap432 1 η*Real.exp (2*η):=by
    unfold rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity
  have h2:0≤rawTopNativeJetTensorCap432 2 c*rawTopNativeJetPolyCap432 2 η*Real.exp (2*η):=by
    unfold rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity
  split <;> nlinarith

theorem rawTopNativeC3PriorQuarticCoverMass432(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η 2
    let B:=3*(rawTopNativePriorQuarticUniformLeafCap432 η)^3*
      Real.exp (η*(rawTopActualC3RouteLength432 z:ℝ))
    let w:=rawTopNativePriorQuarticLeafWeight432 (M:=M) 4 L ρ
    (∀x:X,∑q:Fin 4→S,|rawTopNativeC3PriorQuarticRootTensor432 N x z f c q| *w x q≤B)∧
    (∀s:Fin 4,∀q0:S,(∑x:X,∑q:Fin 4→S,if q s=q0 then
      |rawTopNativeC3PriorQuarticRootTensor432 N x z f c q| *w x q else 0)≤B):=by
  classical
  intro ρ B w
  let C:ℝ:=(rawTopNativePriorQuarticUniformLeafCap432 η)^3*Real.exp (η*(rawTopActualC3RouteLength432 z:ℝ))
  let T:=fun j x q=>rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q
  have hPrice(j:Fin 3):(∏i:Fin 3,rawTopNativeJetTensorCap432 (rawTopNativePriorQuarticLeafDegree432 j i) (c i)*
      rawTopNativeJetPolyCap432 (rawTopNativePriorQuarticLeafDegree432 j i) η*Real.exp (2*η)*
      Real.exp (η*((rawTopDirectC3Route432 z i).length:ℝ)))≤C:=by
    calc
      _≤∏i:Fin 3,rawTopNativePriorQuarticUniformLeafCap432 η*Real.exp (η*((rawTopDirectC3Route432 z i).length:ℝ)):=by
        apply Finset.prod_le_prod
        · intro i _;unfold rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity
        · intro i _
          exact mul_le_mul_of_nonneg_right (rawTopNativePriorQuarticUniformLeafCapBound432 η hη j i (c i)) (Real.exp_nonneg _)
      _=C:=by
        unfold C rawTopActualC3RouteLength432
        rw [Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum]
        simp [Fin.sum_univ_three]
  have h(j:Fin 3):=(rawTopNativePriorQuarticRootTermMass432 (N:=N) (M:=M) L hn η hη z f c j)
  have hw(x:X)(q:Fin 4→S):0≤w x q:=by unfold w rawTopNativePriorQuarticLeafWeight432;positivity
  constructor
  · intro x
    unfold rawTopNativeC3PriorQuarticRootTensor432
    calc
      _≤∑q:Fin 4→S,∑j:Fin 3,|T j x q| *w x q:=by
        apply Finset.sum_le_sum
        intro q _
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (hw x q)
      _=∑j:Fin 3,∑q:Fin 4→S,|T j x q| *w x q:=Finset.sum_comm
      _≤∑_:Fin 3,C:=Finset.sum_le_sum fun j _=>(h j).1 x |>.trans (hPrice j)
      _=B:=by unfold B C;simp [nsmul_eq_mul];ring
  · intro s q0
    unfold rawTopNativeC3PriorQuarticRootTensor432
    calc
      _≤∑x:X,∑q:Fin 4→S,∑j:Fin 3,if q s=q0 then |T j x q| *w x q else 0:=by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro q _
        by_cases hq:q s=q0
        · rw [if_pos hq]
          simp only [hq,if_true,←Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (hw x q)
        · simp [hq]
      _=∑x:X,∑j:Fin 3,∑q:Fin 4→S,if q s=q0 then |T j x q| *w x q else 0:=by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _=∑j:Fin 3,∑x:X,∑q:Fin 4→S,if q s=q0 then |T j x q| *w x q else 0:=Finset.sum_comm
      _≤∑_:Fin 3,C:=Finset.sum_le_sum fun j _=>(h j).2 s q0 |>.trans (hPrice j)
      _=B:=by unfold B C;simp [nsmul_eq_mul];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeC3PriorQuarticCoverMass432
