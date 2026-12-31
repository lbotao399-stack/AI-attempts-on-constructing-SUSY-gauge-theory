import ActualChartUniformGeneratedPayloadAllTargets432
import ActualPathAssignmentPostWickMass432

/-! Fixed structural actual assignment labels with per-assignment
choice of held chart, including complete actual post-Wick graph
and the actual combined scalar/divisor. Their common positive
envelopes remain physical source premises. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualExteriorCoefficientRead851
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
variable {Chart:Type}

abbrev ActualSharedChartAssignment432 :=
  ∀i, SlotChoice (O:=O) (P:=P) i

def actualChartGeneratedVector432
    (a:Chart→∀i,O i→ℂ)(c:Chart→∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h:ℝ)(z:Chart)
    (d:ActualSharedChartAssignment432 (O:=O) (P:=P)):
    ExteriorAlgebra ℂ (Out→₀ℂ):=
  ∑out:Finset Out, generatedActualPayload (a z) (c z) target h out d •
    actualOutputBasis out

theorem actualChartGeneratedVector_coeff432
    (a:Chart→∀i,O i→ℂ)(c:Chart→∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h:ℝ)(z:Chart)
    (d:ActualSharedChartAssignment432 (O:=O) (P:=P))(out:Finset Out):
    actualOutputCoefficient out (actualChartGeneratedVector432 a c target h z d)=
      generatedActualPayload (a z) (c z) target h out d:=by
  classical
  simp [actualChartGeneratedVector432,actualOutputCoefficient]

theorem actualChartGeneratedVector_L1432
    (a:Chart→∀i,O i→ℂ)(c:Chart→∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h:ℝ)(z:Chart)
    (d:ActualSharedChartAssignment432 (O:=O) (P:=P)):
    actualExteriorL1 (actualChartGeneratedVector432 a c target h z d)=
      ∑out:Finset Out, ‖generatedActualPayload (a z) (c z) target h out d‖:=by
  unfold actualExteriorL1
  simp_rw [actualChartGeneratedVector_coeff432]

theorem actualChartUniformGeneratedPostWick432
    (a:Chart→∀i,O i→ℂ)(c:Chart→∀i j,P i j→ℂ)
    (target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b s:ℝ)
    (hh:0<h)(hb:0<b)
    (ho:∀ z i p,‖a z i p‖≤wo i p)
    (hp:∀ z i j p,‖c z i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (chooseChart:ActualSharedChartAssignment432 (O:=O) (P:=P)→Chart)
    (z0:Chart)
    (scalar:Chart→ℂ)(graph:Chart→ExteriorAlgebra ℂ (Out→₀ℂ))
    (Q G:ℝ)(hQ:0≤Q)(hG:0≤G)
    (hscalar:∀ z,‖scalar z‖≤Q)(hgraph:∀ z,actualExteriorL1 (graph z)≤G):
    (∑d:ActualSharedChartAssignment432 (O:=O) (P:=P),
      actualExteriorL1 (scalar (chooseChart d) •
        (graph (chooseChart d)*actualChartGeneratedVector432 a c target h (chooseChart d) d)))
      ≤Q*G*(s+2*(Real.sqrt b/h))^n:=by
  classical
  calc
    _≤∑d:ActualSharedChartAssignment432 (O:=O) (P:=P),
      (Q*G)*actualExteriorL1 (actualChartGeneratedVector432 a c target h (chooseChart d) d):=by
      apply Finset.sum_le_sum
      intro d _
      rw [Step17Source.Occupied.HardTwo.actualExteriorL1_smul']
      calc
        _≤‖scalar (chooseChart d)‖ *
            (actualExteriorL1 (graph (chooseChart d))*
              actualExteriorL1 (actualChartGeneratedVector432 a c target h (chooseChart d) d)):=
          mul_le_mul_of_nonneg_left (actualExteriorL1_mul_le _ _) (norm_nonneg _)
        _ ≤ _ := by
          rw [←mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hscalar _) (hgraph _) (by unfold actualExteriorL1; positivity) hQ)
            (by unfold actualExteriorL1; positivity)
    _=(Q*G)*(∑ d:ActualSharedChartAssignment432 (O:=O) (P:=P),
      ∑out:Finset Out,‖generatedActualPayload (a (chooseChart d))
        (c (chooseChart d)) target h out d‖):=by
      simp_rw [actualChartGeneratedVector_L1432]
      rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left
       (actualChartUniformGeneratedPayloadAllTargets432 a c target wo wp h b s
         hh hb ho hp hopen hpair chooseChart z0) (mul_nonneg hQ hG)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualChartUniformGeneratedPostWick432
