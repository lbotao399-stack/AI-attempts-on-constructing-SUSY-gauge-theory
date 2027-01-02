import ActualPortBufferedInitialPhysicalMark432
import ActualPortTargetCFCMarkedCorrelation432
/-! One actual initial ORIGINAL whole word on the coarse physical
lattice, with literal raw-target a^(4k) tuple smearing weights,
same exact original anchored mark and scale. One coefficient roster
for the complete ordered word, not a product of fitted fields.
The actual compact support/spacing margin is supplied geometrically. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Skye YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Buffered YM.RG Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1400000
variable {m B:Side}
local notation "N"=>CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]{k:ℕ}
def actualPortBufferedInitialSmearCoeff432(a:ℝ)(f:Fin k→ActualPortSpace432→ℂ)(x:Fin k→Site N):ℂ:=
    (a:ℂ)^(4*k)*∏i,f i (actualPortPositionPrefix432 a (x i))
def actualPortBufferedInitialSmearedMark432(X:Sheen m B)(o:Site N)(t:E)(a:ℝ)
    (ord:Site N×ActualPortFieldLight432→Lattice.Order)(d:Site N)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (l:Fin k→ActualPortFieldLight432)(f:Fin k→ActualPortSpace432→ℂ):Mark N:=
  ∑x:Fin k→Site N, star (actualPortBufferedInitialSmearCoeff432 a f x) •
    toMark (actualPortEmuDressedEvaluatedTest432 X o t a⁻¹ ord d Z
      (List.ofFn fun i=>(x i,l i)))
def actualPortBufferedLabelParity432(w:List ActualPortFieldLight432):Bool:=
  match w with
  | []=>false
  | a::w=>Bool.xor (actualPortFieldOdd432 a) (actualPortBufferedLabelParity432 w)
theorem actualPortBufferedActualWordParity432(w:List (Site N×ActualPortFieldLight432)):
    actualPortPhysicalWordParity432 w=actualPortBufferedLabelParity432 (w.map Prod.snd):=by
  induction w with
  | nil=>rfl
  | cons x w ih=>simp only [actualPortPhysicalWordParity432,List.map_cons,actualPortBufferedLabelParity432,ih]
theorem actualPortBufferedTupleParity432(l:Fin k→ActualPortFieldLight432)(x:Fin k→Site N):
    actualPortPhysicalWordParity432 (List.ofFn fun i=>(x i,l i))=
      actualPortBufferedLabelParity432 (List.ofFn l):=by
  rw [actualPortBufferedActualWordParity432,List.map_ofFn]
  rfl
theorem actualPortBufferedMarkSum432{S:Support (More N)}{b:Bool}
    {ι:Type*}(s:Finset ι)(P:ι→Mark N)(h:∀i∈s,AtSupport b S (P i)):
    AtSupport b S (∑i∈s,P i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact AtSupport.zeroM
  | @insert a s ha ih=>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).addM (ih (fun i hi=>h i (by simp [hi])))
theorem actualPortBufferedInitialSmearedSupport432(X:Sheen m B)(o:Site N)(t:E)(a:ℝ)(ha:0<a)
    (ord:Site N×ActualPortFieldLight432→Lattice.Order)(d:Site N)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (l:Fin k→ActualPortFieldLight432)(f:Fin k→ActualPortSpace432→ℂ)(S:Support (More N))
    (hS:∀x:Fin k→Site N,actualPortBufferedInitialSmearCoeff432 a f x≠0→
       actualPortPhysicalWordReadFinset432 (List.ofFn fun i=>(x i,l i))⊆S):
    AtSupport (actualPortBufferedLabelParity432 (List.ofFn l)) S (actualPortBufferedInitialSmearedMark432 X o t a ord d Z l f):=by
  unfold actualPortBufferedInitialSmearedMark432
  apply actualPortBufferedMarkSum432
  intro x hx
  by_cases h:actualPortBufferedInitialSmearCoeff432 a f x=0
  · rw [h,star_zero,zero_smul]
    exact AtSupport.zeroM
  · have hM:=actualPortBufferedInitialPhysicalMark432 X o t a⁻¹ (inv_nonneg.mpr ha.le) ord d Z hZ
      (List.ofFn fun i=>(x i,l i))
    rw [actualPortBufferedTupleParity432] at hM
    exact (hM.mono (hS x h)).smulM _
end
end Paper
#print axioms Paper.actualPortBufferedMarkSum432
#print axioms Paper.actualPortBufferedInitialSmearedSupport432
