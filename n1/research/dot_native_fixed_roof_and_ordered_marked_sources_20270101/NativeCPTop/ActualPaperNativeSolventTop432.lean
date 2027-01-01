import ActualPaperSU2ConjugationInnerLight432
import YM.CF.Reef.Ice
import YM.Extra.WILSON_STARTUP.Design
namespace Paper
open YM YM.CF YM.CF.Reef YM.CF.SU YM.RG YM.WilsonStartup Matrix
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 700000
/-- Actual SU2 Lie conjugation is inner by the same J already verified on
the actual native group. This is not a statement for arbitrary complex M2. -/
theorem actualPaperNativeFrolicInner432(c:Ox):frolic c=group.adjoint actualPaperSU2InnerJ432 c:=by
  apply group.colorMat_injective
  rw [fizz,group.mat_adjoint]
  let X:Matrix (Fin 2) (Fin 2) ℂ:=group.colorMat c
  have h:=Thera.league.mp (group.colorMat_mem c)
  have hdiag:X 1 1= -X 0 0:=by
    have ht: X 0 0+X 1 1=0:=by
      have ht':X.trace=0:=h.2
      rwa [trace_fin_two] at ht'
    linear_combination ht
  have hstar(i j:Fin 2):star (X j i)= -X i j:=congrFun (congrFun h.1 i) j
  unfold Gauge.conjugate
  change cc X=fund actualPaperSU2InnerJ432*X*star (fund actualPaperSU2InnerJ432)
  rw [actualPaperSU2InnerJFund432]
  change cc X= (!![0,1;-1,0]:Matrix (Fin 2) (Fin 2) ℂ)*X*star (!![0,1;-1,0]:Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  change star (X i j)=_
  rw [hstar j i]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Matrix.vecMul,dotProduct,hdiag]
/-- Exact body of the original `Reef.market` from Aqua, with no heavy
auxiliary thermal import. The actual native solvent alias is separate. -/
def actualPaperNativeMarket432{k:ℕ}(F:Atom group k):Atom group k:=
  { F with coeff:=fun i=>(F.coeff i+F.poly (fun j=>frolic (EuclideanSpace.basisFun group.ColorIndex ℝ (i j))))/2 }
def actualPaperNativeSolvent432(T:PathData group):PathData group:=
  {T with cubic:=actualPaperNativeMarket432 ∘ T.cubic,quartic:=actualPaperNativeMarket432 ∘ T.quartic}
/-- Every native invariant tensor remains exactly the same atom under this
CP symmetrization, not merely its total action at healthy fields. -/
theorem actualPaperNativeMarketInvariant432{k:ℕ}(F:Atom group k)(h:F.Invariant):actualPaperNativeMarket432 F=F:=by
  unfold actualPaperNativeMarket432
  congr 1
  funext i
  have hpoly:F.poly (fun j=>EuclideanSpace.basisFun group.ColorIndex ℝ (i j))=F.coeff i:=by
    unfold Atom.poly
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hne
      have he:∃j,b j≠i j:=Function.ne_iff.mp hne
      obtain ⟨j,hj⟩:=he
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj,Ne.symm hj]) ,mul_zero]
    · simp
  simp_rw [actualPaperNativeFrolicInner432]
  rw [h actualPaperSU2InnerJ432 _,hpoly]
  ring
/-- At the exact original native Wilson top, CP solvent does not change
any path coefficient because SU2 charge conjugation is inner. -/
theorem actualPaperNativeSolventTop432(c:Clip):actualPaperNativeSolvent432 (Design.top group c)=Design.top group c:=by
  unfold actualPaperNativeSolvent432
  congr 1
  · funext i
    apply actualPaperNativeMarketInvariant432
    intro u v
    unfold Design.top
    rw [Design.extract_poly,Design.extract_poly]
    rfl
  · funext i
    apply actualPaperNativeMarketInvariant432
    intro u v
    unfold Design.top Design.four
    rw [Design.extract_poly,Design.extract_poly]
    split
    · exact Design.panel_invariant c u v
    · rfl
end
end Paper
#print axioms Paper.actualPaperNativeFrolicInner432
#print axioms Paper.actualPaperNativeMarketInvariant432
#print axioms Paper.actualPaperNativeSolventTop432
