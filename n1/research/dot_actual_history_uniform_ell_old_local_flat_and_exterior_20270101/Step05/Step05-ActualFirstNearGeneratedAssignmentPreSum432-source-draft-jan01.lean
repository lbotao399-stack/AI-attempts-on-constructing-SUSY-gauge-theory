import Step05ActualFullPathMatchingNearSlotReserve432
import Step05ActualPhysicalAssignmentDifferencePreSum432
import OriginalActualWickAllOutputBound851

/-! Actual generated all-output payload and its signed comparison
pre-sum, with true per-slot near/open radii. One common pair
auxiliary and actual valid assignment cancellation. -/
noncomputable section
namespace XuGap.ActualWickGeneratedBase851
open XuGap.ActualRecordPathAssignments851 XuGap.ActualWickOrderedRecords851
open XuGap.MagneticGrid
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

theorem actualFirstNearGeneratedAllTargetPreSum432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b B:ℝ)
    (hh:0<h)(hb:0<b)(near:Finset (Fin n))(s:Fin n→ℝ)
    (ho:∀i p,‖a i p‖≤wo i p)(hp:∀i j p,‖c i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s i)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (hslots:∀i,s i+2*(Real.sqrt b/h)≤if i∈near then B else 1):
    (∑d:∀i,SlotChoice (O:=O) (P:=P) i,∑out:Finset Out,
      ‖generatedActualPayload a c target h out d‖)≤B^near.card:=by
  classical
  calc
    _≤∑d:∀i,SlotChoice (O:=O) (P:=P) i,
      actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q)
        (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=
      Finset.sum_le_sum (fun d _=>actualGeneratedPayloadAllTargets a c target wo wp h ho hp d)
    _≤_:=by
      apply actualFullPathMatchingNearSlotReserve432 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q)
        (Real.sqrt b/h) B (div_pos (Real.sqrt_pos.2 hb) hh) near
      · intro i q
        exact actualPathWeightNonneg _ _ _ (fun p=>(norm_nonneg _).trans (ho i p))
          (fun j p=>(norm_nonneg _).trans (hp i j p)) q
      · intro i
        exact (actualGeneratedPathRow (wo i) (wp i) h b (s i) hh hb (hopen i) (hpair i)).trans (hslots i)

theorem actualFirstNearGeneratedAssignmentDifferencePreSum432
    (aP aM:∀i,O i→ℂ)(cP cM:∀i j,P i j→ℂ)(target:∀i,O i→Out)
    (h t b B:ℝ)(ht:1≤t)(hh:0<h)(hb:0<b)(near:Finset (Fin n))(s:Fin n→ℝ)
    (wo do_:∀i,O i→ℝ)(wp dp:∀i j,P i j→ℝ)
    (ho:∀i p,‖aM i p‖≤wo i p)(hp:∀i j p,‖cM i j p‖≤wp i j p)
    (hdO:∀i p,‖aP i p-aM i p‖≤do_ i p)(hdP:∀i j p,‖cP i j p-cM i j p‖≤dp i j p)
    (hopen:∀i,∑p,wo i p+t*do_ i p≤s i)
    (hpair:∀i,∑j,∑p,wp i j p+t*dp i j p≤b)
    (hslots:∀i,s i+2*(Real.sqrt b/h)≤if i∈near then B else 1):
    t*(∑d:∀i,SlotChoice (O:=O) (P:=P) i,∑out:Finset Out,
      ‖generatedActualPayload aP cP target h out d-
        generatedActualPayload aM cM target h out d‖)≤B^near.card:=by
  classical
  have ht0:0≤t:=by linarith
  let W:=fun(d:∀i,SlotChoice (O:=O) (P:=P) i)=>
    actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
      (fun _ q=>actualPathChoiceKey q)
      (fun i q=>actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
        (fun j p=>wp i j p+t*dp i j p) h q) d
  calc
    _=∑d:∀i,SlotChoice (O:=O) (P:=P) i,t*(∑out:Finset Out,
      ‖generatedActualPayload aP cP target h out d-
        generatedActualPayload aM cM target h out d‖):=by rw [Finset.mul_sum]
    _≤∑d,W d:=Finset.sum_le_sum (fun d _=>
      actualGeneratedPayloadDifferenceAllTargets432 aP aM cP cM target h t ht hh
        wo do_ wp dp ho hp hdO hdP d)
    _≤_:=by
      unfold W
      apply actualFullPathMatchingNearSlotReserve432 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q)
        (fun i q=>actualPathChoiceWeight (fun p=>wo i p+t*do_ i p)
          (fun j p=>wp i j p+t*dp i j p) h q)
        (Real.sqrt b/h) B (div_pos (Real.sqrt_pos.2 hb) hh) near
      · intro i q
        exact actualPathWeightNonneg _ _ _ (fun p=>add_nonneg ((norm_nonneg _).trans (ho i p))
          (mul_nonneg ht0 ((norm_nonneg _).trans (hdO i p))))
          (fun j p=>add_nonneg ((norm_nonneg _).trans (hp i j p))
            (mul_nonneg ht0 ((norm_nonneg _).trans (hdP i j p)))) q
      · intro i
        exact (actualGeneratedPathRow _ _ h b (s i) hh hb (hopen i) (hpair i)).trans (hslots i)

end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualFirstNearGeneratedAssignmentDifferencePreSum432
