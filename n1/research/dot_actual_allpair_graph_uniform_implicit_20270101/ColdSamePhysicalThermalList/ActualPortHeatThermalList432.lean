import ActualPortHeatActualRosterScalar432
import ActualPortHeatLogistic432
/-! Same literal paired list yields both exp(2sH) pair matrix and
tanh thermal occupation by exact scalar logistic identity.  There
is no independent physical eigentable or approximation. -/
namespace Paper
open YM YM.CF Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][Nonempty n]
theorem actualPortHeatThermalList432(H J:Op n)(hH:IsSelfAdjoint H)
    (L:List (ActualPortLabeledEigenPair432 n))
    (hCFC:∀f:ℝ→ℝ,cfc f H=∑i:Fin L.length,(f (L.get i).1:ℂ) •
      actualPortHeatPairP432 (actualPortHeatActualPair432 (L.get i)))(s:ℝ):
    let l:=L.map fun p=>((Real.exp (2*(s*p.1)):ℂ),actualPortHeatActualPair432 p)
    ((l.map fun e=>e.1 • (actualPortHeatPairP432 e.2*J)).sum=
      cfc (fun x:ℝ=>Real.exp (2*(s*x))) H*J) ∧
    ((l.map fun e=>(e.1/(1+e.1)) • (J*actualPortHeatPairP432 e.2)).sum=
      J*((1/2:ℝ) • ((1:Op n)+cfc (fun x:ℝ=>Real.tanh (s*x)) H))) :=by
  intro l
  have hCFCList:∀f:ℝ→ℝ,cfc f H=(L.map fun p=>(f p.1:ℂ) •
      actualPortHeatPairP432 (actualPortHeatActualPair432 p)).sum:=by
    intro f;rw [actualPortHeatRosterSumGet432];exact hCFC f
  have hE:=hCFCList (fun x=>Real.exp (2*(s*x)))
  constructor
  · rw [hE]
    unfold l
    simp only [List.map_map,Function.comp_def]
    have hSum:∀L':List (ActualPortLabeledEigenPair432 n),
        (L'.map fun p=>(Real.exp (2*(s*p.1)):ℂ) • (actualPortHeatPairP432 (actualPortHeatActualPair432 p)*J)).sum=
        (L'.map fun p=>(Real.exp (2*(s*p.1)):ℂ) • actualPortHeatPairP432 (actualPortHeatActualPair432 p)).sum*J:=by
      intro L'
      induction L' with
      | nil=>simp
      | cons p L' ih=>simp only [List.map_cons,List.sum_cons,add_mul,smul_mul_assoc,ih]
    exact hSum L
  · have hI:(1:Op n)=(L.map fun p=>actualPortHeatPairP432 (actualPortHeatActualPair432 p)).sum:=by
      have h:=hCFCList (fun _=>1)
      rw [cfc_const_one ℝ H] at h
      simpa only [Complex.ofReal_one,one_smul] using h
    have hF:∀L':List (ActualPortLabeledEigenPair432 n),
        (L'.map fun p=>(((1+Real.tanh (s*p.1))/2:ℝ):ℂ) •
          actualPortHeatPairP432 (actualPortHeatActualPair432 p)).sum=
          (1/2:ℝ) • ((L'.map fun p=>actualPortHeatPairP432 (actualPortHeatActualPair432 p)).sum+
            (L'.map fun p=>(Real.tanh (s*p.1):ℂ) • actualPortHeatPairP432 (actualPortHeatActualPair432 p)).sum):=by
      intro L'
      induction L' with
      | nil=>simp
      | cons p L' ih=>
        simp only [List.map_cons,List.sum_cons,ih]
        push_cast
        module
    have hf:cfc (fun x:ℝ=>(1+Real.tanh (s*x))/2) H=
        (1/2:ℝ) • ((1:Op n)+cfc (fun x:ℝ=>Real.tanh (s*x)) H):=by
      rw [hCFCList,hI,hCFCList]
      exact hF L
    rw [←hf,hCFCList]
    unfold l
    simp only [List.map_map,Function.comp_def]
    have hSum:∀L':List (ActualPortLabeledEigenPair432 n),
        (L'.map fun p=>((Real.exp (2*(s*p.1)):ℂ)/(1+(Real.exp (2*(s*p.1)):ℂ))) •
          (J*actualPortHeatPairP432 (actualPortHeatActualPair432 p))).sum=
        J*(L'.map fun p=>(((1+Real.tanh (s*p.1))/2:ℝ):ℂ) •
          actualPortHeatPairP432 (actualPortHeatActualPair432 p)).sum:=by
      intro L'
      induction L' with
      | nil=>simp
      | cons p L' ih=>
        simp only [List.map_cons,List.sum_cons,mul_add,mul_smul_comm,ih]
        congr 1
        have h:((Real.exp (2*(s*p.1)):ℂ)/(1+(Real.exp (2*(s*p.1)):ℂ)))=
            ((1+Real.tanh (s*p.1))/2:ℝ):=by exact_mod_cast actualPortHeatLogistic432 (s*p.1)
        rw [h]
    exact hSum L

end
end Paper
#print axioms Paper.actualPortHeatThermalList432
