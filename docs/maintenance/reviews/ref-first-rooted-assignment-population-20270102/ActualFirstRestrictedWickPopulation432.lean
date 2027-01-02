import OriginalActualWickAllOutputBound851
import ActualFirstRootedAssignmentPositiveHit432

/-! Actual restricted assignment support: use the original
nonnegative per-assignment estimate BEFORE summation. A signed
all-assignment bound does not bound a selected subset. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
 ActualWickUniqueness851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
 ActualOrderedPathProduct851 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851
 ActualCanonicalOpenWord851 XuGap.MagneticGrid
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
local notation "Assignment" => ∀i,SlotChoice (O:=O) (P:=P) i

/-- Original all-output assignment majorant restricted BEFORE
summation; permits actual complete augmented component cuts. -/
theorem actualRestrictedFinitePopulationAllTargetsBound432 (keep:Finset Assignment)
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b s:ℝ)
    (hh:0<h)(hb:0<b)
    (ho:∀i p,‖a i p‖≤wo i p)(hp:∀i j p,‖c i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b):
    (∑d∈keep,∑out:Finset Out,‖generatedActualPayload a c target h out d‖)≤
      (s+2*(Real.sqrt b/h))^n:=by
  classical
  have hn:∀d:Assignment,0≤actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=by
    intro d
    exact (Finset.sum_nonneg (fun out (_:out∈(Finset.univ:Finset (Finset Out)))=>norm_nonneg _)).trans
      (actualGeneratedPayloadAllTargets a c target wo wp h ho hp d)
  calc
    _≤∑d∈keep,actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=
      Finset.sum_le_sum (fun d _=>actualGeneratedPayloadAllTargets a c target wo wp h ho hp d)
    _≤∑d:Assignment,actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ keep) (fun d _ _=>hn d)
    _≤_:=by
      have hu:0<Real.sqrt b/h:=div_pos (Real.sqrt_pos.2 hb) hh
      have bound:=actualFullPathMatchingAggregate851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q)
        (Real.sqrt b/h) (s+2*(Real.sqrt b/h)) hu
        (fun i q=>actualPathWeightNonneg (wo i) (wp i) h
          (fun p=>(norm_nonneg _).trans (ho i p)) (fun j p=>(norm_nonneg _).trans (hp i j p)) q)
        (fun i=>actualGeneratedPathRow (wo i) (wp i) h b s hh hb (hopen i) (hpair i))
      simpa using bound

/-- Exact original output assignment population at a true projected
interior read hit. Keep filter comes from the actual complete local
record; both the subset restriction and the union of slot hits are
paid before any signed coefficient sum. -/
theorem actualRestrictedFinitePopulationRootAllTargetsBound432 (keep:Finset Assignment)
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b s:ℝ)
    (hh:0<h)(hb:0<b)(hs:0≤s)
    (ho:∀i p,‖a i p‖≤wo i p)(hp:∀i j p,‖c i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (hit:∀i,SlotChoice (O:=O) (P:=P) i→Bool):
    (∑d∈keep,if ∃i,hit i (d i)=true then ∑out:Finset Out,‖generatedActualPayload a c target h out d‖ else 0)≤
      (∑i:Fin n,∑q:SlotChoice (O:=O) (P:=P) i,if hit i q then
        actualPathChoiceWeight (wo i) (wp i) h q*actualPathAux851 (Real.sqrt b/h) (actualPathChoiceKey q) else 0)*
      (s+2*(Real.sqrt b/h))^(n-1):=by
  classical
  let key:=Function.Embedding.refl (Fin n)
  let dec:=fun (i:Fin n) (q:SlotChoice (O:=O) (P:=P) i)=>actualPathChoiceKey q
  let w:=fun (i:Fin n) (q:SlotChoice (O:=O) (P:=P) i)=>actualPathChoiceWeight (wo i) (wp i) h q
  have hn:∀d:Assignment,0≤actualValidPathBareWeight851 key dec w d:=by
    intro d
    exact (Finset.sum_nonneg (fun out (_:out∈(Finset.univ:Finset (Finset Out)))=>norm_nonneg _)).trans
      (actualGeneratedPayloadAllTargets a c target wo wp h ho hp d)
  calc
    _≤∑d∈keep,if ∃i,hit i (d i)=true then actualValidPathBareWeight851 key dec w d else 0:=by
      apply Finset.sum_le_sum
      intro d _
      split
      · exact actualGeneratedPayloadAllTargets a c target wo wp h ho hp d
      · rfl
    _≤∑d:Assignment,if ∃i,hit i (d i)=true then actualValidPathBareWeight851 key dec w d else 0:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ keep) (fun d _ _=>by split;exact hn d;positivity)
    _≤_:=by
      have hu:0<Real.sqrt b/h:=div_pos (Real.sqrt_pos.2 hb) hh
      have hr:0≤s+2*(Real.sqrt b/h):=by positivity
      have hd:=actualMatchingPopulationRootHit432 key dec w (Real.sqrt b/h) (s+2*(Real.sqrt b/h)) hu hr
        (fun i q=>actualPathWeightNonneg (wo i) (wp i) h
          (fun p=>(norm_nonneg _).trans (ho i p)) (fun j p=>(norm_nonneg _).trans (hp i j p)) q)
        (fun i=>actualGeneratedPathRow (wo i) (wp i) h b s hh hb (hopen i) (hpair i)) hit
      simpa [key,dec,w] using hd

end
end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualRestrictedFinitePopulationAllTargetsBound432

#print axioms XuGap.ActualWickGeneratedBase851.actualRestrictedFinitePopulationRootAllTargetsBound432
