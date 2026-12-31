import OriginalActualFinitePayloadAllTargetsBound851

/-! The actual physical Wick assignment bound is uniform
before summing the assigned labels. Each assignment may use
a DIFFERENT permitted numerical chart, but its structural
target/path/partner labels and common positive price are fixed.
This is the exact finite native receiver for the sum of chart
suprema, not a statement that those chart prices exist. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
 ActualWickRecordDecoration851 ActualWickUniqueness851
 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
 ActualOrderedPathProduct851 ActualExteriorCoefficientRead851
 ActualGeneratedPathRow851 ActualCanonicalOpenWord851 XuGap.MagneticGrid
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
variable {Chart:Type}

/-- This stronger choosing-chart-after-assignment inequality
implies the finite-family sum of chart suprema. No exchange
of a chart supremum with a signed Wick sum. -/
theorem actualChartUniformGeneratedPayloadAllTargets432
    (a:Chart→∀i,O i→ℂ)(c:Chart→∀i j,P i j→ℂ)
    (target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b s:ℝ)
    (hh:0<h)(hb:0<b)
    (ho:∀ z i p,‖a z i p‖≤wo i p)
    (hp:∀ z i j p,‖c z i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (chooseChart:(∀i,SlotChoice (O:=O) (P:=P) i)→Chart)
    (z0:Chart):
    (∑d:∀i,SlotChoice (O:=O) (P:=P) i,
      ∑out:Finset Out,‖generatedActualPayload (a (chooseChart d))
        (c (chooseChart d)) target h out d‖)
      ≤(s+2*(Real.sqrt b/h))^n:=by
  classical
  have hu:0<Real.sqrt b/h:=div_pos (Real.sqrt_pos.2 hb) hh
  calc
    _≤∑d:∀i,SlotChoice (O:=O) (P:=P) i,
      actualValidPathBareWeight851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q) d:=
      Finset.sum_le_sum (fun d _=>actualGeneratedPayloadAllTargets
        (a (chooseChart d)) (c (chooseChart d)) target wo wp h
        (ho (chooseChart d)) (hp (chooseChart d)) d)
    _≤_:=by
      have bound:=actualFullPathMatchingAggregate851 (Function.Embedding.refl (Fin n))
        (fun _ q=>actualPathChoiceKey q) (fun i q=>actualPathChoiceWeight (wo i) (wp i) h q)
        (Real.sqrt b/h) (s+2*(Real.sqrt b/h)) hu
        (fun i q=>actualPathWeightNonneg (wo i) (wp i) h
          (fun p=>(norm_nonneg _).trans (ho z0 i p))
          (fun j p=>(norm_nonneg _).trans (hp z0 i j p)) q)
        (fun i=>actualGeneratedPathRow (wo i) (wp i) h b s hh hb (hopen i) (hpair i))
      simpa using bound

end
end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualChartUniformGeneratedPayloadAllTargets432
