import ActualOldNativeOrderedCoarseMarkCompression432
import ActualOldNativeOrderedMixedSliceDerivative432
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-! Exact actual ordered external mark family. Each mark is the
original physical left insertion with its own real parameter.
Derivative in a new first mark is the literal next ordered mixed
value, via curry/slice identity, not an assumption that the Lie
vector fields commute. A C^{length+1} actual parameter chart is
the explicit smoothness premise. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators ContDiff
variable {m:ℕ}[NeZero m]{M Fout:Type}[NormedAddCommGroup Fout][NormedSpace ℝ Fout]
local notation "A"=>ActualFrameInput m

def actualOldNativeOrderedPhysicalMarkFamily432(f:Config m→Fout)(dir:M→A)
    (as:List M)(V:Config m)(z:Fin as.length→ℝ):Fout:=
  f (actualOldNativeOrderedInsertions432 V (List.ofFn (fun i=>z i • dir (as.get i))))

def actualOldNativeOrderedPhysicalMarkedValue432(f:Config m→Fout)(dir:M→A)
    (as:List M)(V:Config m):Fout:=
  iteratedFDeriv ℝ as.length (actualOldNativeOrderedPhysicalMarkFamily432 f dir as V) 0
    (fun i=>Pi.single i 1)

theorem actualOldNativeOrderedPhysicalMarkFamilyCons432(f:Config m→Fout)(dir:M→A)
    (a:M)(as:List M)(V:Config m)(t:ℝ)(z:Fin as.length→ℝ):
    actualOldNativeOrderedPhysicalMarkFamily432 f dir (a::as) V (Fin.cons t z)=
      actualOldNativeOrderedPhysicalMarkFamily432 f dir as
        (actualOldPhysicalInsertedField432 V (t•dir a)) z:=by
  unfold actualOldNativeOrderedPhysicalMarkFamily432
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,List.get_cons_zero,List.get_cons_succ',
    actualOldNativeOrderedInsertions432]

def actualOldNativeMarkConsCLM432(k:ℕ):(ℝ×(Fin k→ℝ))→L[ℝ](Fin (k+1)→ℝ):=
  LinearMap.toContinuousLinearMap {
    toFun:=fun z=>Fin.cons z.1 z.2
    map_add':=by intro a b;funext i;refine Fin.cases ?_ (fun i=>?_) i <;> rfl
    map_smul':=by intro r a;funext i;refine Fin.cases ?_ (fun i=>?_) i <;> rfl }

def actualOldNativeMarkSplitCLM432(k:ℕ):(Fin (k+1)→ℝ)→L[ℝ](ℝ×(Fin k→ℝ)):=
  LinearMap.toContinuousLinearMap {
    toFun:=fun z=>(z 0,fun i=>z i.succ)
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }

theorem actualOldNativeMarkConsSplit432(k:ℕ)(z:Fin (k+1)→ℝ):
    actualOldNativeMarkConsCLM432 k (actualOldNativeMarkSplitCLM432 k z)=z:=by
  funext i
  refine Fin.cases ?_ (fun i=>?_) i <;> rfl

theorem actualOldNativeMarkSplitBasis432(k:ℕ):
    (fun i:Fin (k+1)=>actualOldNativeMarkSplitCLM432 k (Pi.single i (1:ℝ)))=
      Fin.cons ((1:ℝ),(0:Fin k→ℝ)) (fun i=>((0:ℝ),Pi.single i (1:ℝ))):=by
  funext i
  refine Fin.cases ?_ (fun i=>?_) i
  · apply Prod.ext
    · simp [actualOldNativeMarkSplitCLM432]
    · funext j
      simp [actualOldNativeMarkSplitCLM432,Pi.single_apply]
  · apply Prod.ext
    · simp [actualOldNativeMarkSplitCLM432,Pi.single_apply]
    · funext j
      simp [actualOldNativeMarkSplitCLM432,Pi.single_apply]

theorem actualOldNativeOrderedPhysicalMarkDerivative432(f:Config m→Fout)(dir:M→A)
    (a:M)(as:List M)(V:Config m)
    (h:ContDiffAt ℝ (as.length+1:ℕ∞ω)
      (actualOldNativeOrderedPhysicalMarkFamily432 f dir (a::as) V) 0):
    HasDerivAt (fun t:ℝ=>actualOldNativeOrderedPhysicalMarkedValue432 f dir as
      (actualOldPhysicalInsertedField432 V (t•dir a)))
      (actualOldNativeOrderedPhysicalMarkedValue432 f dir (a::as) V) 0:=by
  let k:=as.length
  let F:=actualOldNativeOrderedPhysicalMarkFamily432 f dir (a::as) V
  let P:=actualOldNativeMarkConsCLM432 k
  let Q:=actualOldNativeMarkSplitCLM432 k
  let G:=F∘P
  have hG:ContDiffAt ℝ (k+1:ℕ∞ω) G 0:=by
    have hF:ContDiffAt ℝ (k+1:ℕ∞ω) F (P 0):=by rw [map_zero];exact h
    exact hF.comp _ P.contDiff.contDiffAt
  have he(t:ℝ):(fun z:Fin k→ℝ=>G (t,z))=
    actualOldNativeOrderedPhysicalMarkFamily432 f dir as (actualOldPhysicalInsertedField432 V (t•dir a)):=by
    funext z
    exact actualOldNativeOrderedPhysicalMarkFamilyCons432 f dir a as V t z
  have hF:G∘Q=F:=by
    funext z
    exact congrArg F (actualOldNativeMarkConsSplit432 k z)
  have hh:=actualOldNativeOrderedMixedSliceDerivative432 G k (fun i=>Pi.single i (1:ℝ)) hG
  have hval:actualOldNativeOrderedPhysicalMarkedValue432 f dir (a::as) V=
      iteratedFDeriv ℝ (k+1) G 0
        (Fin.cons ((1:ℝ),(0:Fin k→ℝ)) (fun i=>((0:ℝ),Pi.single i (1:ℝ)))):=by
    change iteratedFDeriv ℝ (k+1) F 0 (fun i=>Pi.single i (1:ℝ))=_
    rw [←hF,rawTopNativeLocalLinearJetPullbackAt432 Q G 0 (k+1)
      (by simpa only [map_zero,Nat.cast_add,Nat.cast_one] using hG),map_zero]
    change iteratedFDeriv ℝ (k+1) G 0
      (fun i=>Q (Pi.single i (1:ℝ)))=_
    rw [actualOldNativeMarkSplitBasis432]
  rw [←hval] at hh
  have hfun:(fun t:ℝ=>iteratedFDeriv ℝ k (fun z:Fin k→ℝ=>G (t,z)) 0
      (fun i=>Pi.single i (1:ℝ)))=
    (fun t:ℝ=>actualOldNativeOrderedPhysicalMarkedValue432 f dir as (actualOldPhysicalInsertedField432 V (t•dir a))):=by
    funext t
    rw [he t] <;> rfl
  rw [hfun] at hh
  exact hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedPhysicalMarkFamilyCons432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedPhysicalMarkDerivative432
