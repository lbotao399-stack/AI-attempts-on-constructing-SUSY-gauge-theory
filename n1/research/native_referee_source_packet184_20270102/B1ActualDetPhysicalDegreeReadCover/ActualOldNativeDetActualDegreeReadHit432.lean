import ActualOldNativeDetDegreeReadHit432
/-! Literal complete read lists of the original physical determinant
window and covariance labels, including both endpoints and every
interior occurrence. Each actual marked degree mass is paid by the
original weighted U13 degree root payer plus one distance shell. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators
noncomputable section
variable {E:Type}[Fintype E][DecidableEq E]
local notation "Col"=>E×Fin 3
theorem actualOldNativeDetWindowReadDistance432(d:Col→Col→ℝ)(hd:∀i j,0≤d i j)
    (hzero:∀i,d i i=0)(htri:∀i j k,d i j≤d i k+d k j)
    (ref:Bool)(i x:Col)(k:ℕ)(w:Fin k→Col)(p:Col)
    (hp:p∈actualFirstPhysicalDeterminantReads432 (.windowTail ref i x k w)):
    d i p≤d i x+actualOldNativeDetWordDistance432 d x i k w:=by
  change p∈i::x::List.ofFn w++[i] at hp
  simp only [List.cons_append,List.mem_cons] at hp
  rcases hp with h|h
  · subst p;rw [hzero];exact add_nonneg (hd i x) (actualOldNativeDetWordDistanceNonneg432 d hd _ _ _ _)
  · have hh:p∈x::List.ofFn w++[i]:=by simpa only [List.cons_append,List.mem_cons] using h
    exact (htri i p x).trans (add_le_add (le_refl _) (actualOldNativeDetWordReadDistance432 d hd hzero htri x i k w p hh))
theorem actualOldNativeDetCovReadDistance432(d:Col→Col→ℝ)(hd:∀i j,0≤d i j)
    (hzero:∀i,d i i=0)(htri:∀i j k,d i j≤d i k+d k j)
    (i:Col)(k:ℕ)(w:Fin k→Col)(p:Col)(hp:p∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w)):
    d i p≤actualOldNativeDetWordDistance432 d i i k w:=
  actualOldNativeDetWordReadDistance432 d hd hzero htri i i k w p hp
theorem actualOldNativeDetWindowDegreeReadHit432(A Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (d:Col→Col→ℝ)(hd:∀i j,0≤d i j)(hzero:∀i,d i i=0)(htri:∀i j k,d i j≤d i k+d k j)
    (η C S:ℝ)(hη:0≤η)(hC:0≤C)(ref:Bool)(k:ℕ)
    (hRoot:∀i:Col,∑x:Col,∑w:Fin k→Col,
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail ref i x k w)| *
        Real.exp (η*(d i x+actualOldNativeDetWordDistance432 d x i k w))≤C)
    (hShell:∀p:Col,∑i:Col,Real.exp (-η*d i p)≤S)(p:Col):
    (∑i:Col,∑x:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.windowTail ref i x k w) then
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail ref i x k w)| else 0)≤S*C:=by
  classical
  let f:=fun i:Col=>fun z:Col×(Fin k→Col)=>Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail ref i z.1 k z.2)|
  let travel:=fun i:Col=>fun z:Col×(Fin k→Col)=>d i z.1+actualOldNativeDetWordDistance432 d z.1 i k z.2
  let reads:=fun i:Col=>fun z:Col×(Fin k→Col)=>actualFirstPhysicalDeterminantReads432 (.windowTail ref i z.1 k z.2)
  have h:=actualOldNativeDetDegreeReadHit432 d η C S hη hC f travel reads
    (fun _ _=>Real.sqrt_nonneg _) (fun i z p hp=>actualOldNativeDetWindowReadDistance432 d hd hzero htri ref i z.1 k z.2 p hp)
    (fun i=>by simpa only [Fintype.sum_prod_type,f,travel] using hRoot i) hShell p
  simpa only [Fintype.sum_prod_type,f,reads] using h
theorem actualOldNativeDetCovDegreeReadHit432(A Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (d:Col→Col→ℝ)(hd:∀i j,0≤d i j)(hzero:∀i,d i i=0)(htri:∀i j k,d i j≤d i k+d k j)
    (η C S:ℝ)(hη:0≤η)(hC:0≤C)(k:ℕ)
    (hRoot:∀i:Col,∑w:Fin k→Col,
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w)| *
        Real.exp (η*actualOldNativeDetWordDistance432 d i i k w)≤C)
    (hShell:∀p:Col,∑i:Col,Real.exp (-η*d i p)≤S)(p:Col):
    (∑i:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w) then
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w)| else 0)≤S*C:=by
  classical
  have hh:=actualOldNativeDetDegreeReadHit432 d η C S hη hC
    (fun i w=>Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w)|)
    (fun i w=>actualOldNativeDetWordDistance432 d i i k w)
    (fun i w=>actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w))
    (fun _ _=>Real.sqrt_nonneg _) (fun i w p hp=>actualOldNativeDetCovReadDistance432 d hd hzero htri i k w p hp)
    hRoot hShell p
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp:p∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w) <;> simp [hp]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowReadDistance432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetCovReadDistance432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowDegreeReadHit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetCovDegreeReadHit432
