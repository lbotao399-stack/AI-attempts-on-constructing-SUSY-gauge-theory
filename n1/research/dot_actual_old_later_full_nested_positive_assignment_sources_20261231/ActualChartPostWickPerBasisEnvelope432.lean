import ActualChartGeneratedPerBasisEnvelope432

/-! Common per-OUTPUT basis positive price after the genuine
actual selected graph product. A chart may vary after each
input assignment AND output coordinate; the graph's OWN
common basis prices are required. This is the source for
the next chronological prior marked coefficient envelope. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {n:ℕ}{Out:Type}[LinearOrder Out][Fintype Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
variable {Chart:Type}

def actualChartPostWickPerBasisEnvelope432
    (target:∀i,O i→Out)
    (wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (Q:ℝ)(gPrice:Finset Out→ℝ)
    (d:ActualSharedChartAssignment432 (O:=O)(P:=P))(out:Finset Out):ℝ:=
  Q*actualOldPositiveExteriorBasisProduct432 gPrice
    (actualGeneratedPerBasisEnvelope432 target wo wp h d) out

theorem actualChartPostWickPerBasisEnvelope_bound432
    (a:Chart→∀i,O i→ℂ)(c:Chart→∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h:ℝ)
    (scalar:Chart→ℂ)(graph:Chart→ExteriorAlgebra ℂ (Out→₀ℂ))
    (Q:ℝ)(gPrice:Finset Out→ℝ)
    (ho:∀z i p,‖a z i p‖≤wo i p)(hp:∀z i j p,‖c z i j p‖≤wp i j p)
    (hQ:∀z,‖scalar z‖≤Q)
    (hG:∀z B,‖actualOutputCoefficient B (graph z)‖≤gPrice B)
    (z:Chart)(d:ActualSharedChartAssignment432 (O:=O)(P:=P))(out:Finset Out):
    ‖actualOutputCoefficient out (scalar z •
        (graph z*actualChartGeneratedVector432 a c target h z d))‖≤
      actualChartPostWickPerBasisEnvelope432 target wo wp h Q gPrice d out:=by
  simp only [map_smul,smul_eq_mul,norm_mul]
  unfold actualChartPostWickPerBasisEnvelope432
  have hv:∀B,‖actualOutputCoefficient B (actualChartGeneratedVector432 a c target h z d)‖≤
      actualGeneratedPerBasisEnvelope432 target wo wp h d B:=by
    intro B
    rw [actualChartGeneratedVector_coeff432]
    exact actualGeneratedPerBasisEnvelope_bound432 (a z) (c z) target wo wp h (ho z) (hp z) d B
  have hg:=actualOldPositiveExteriorBasisProduct_bound432 (graph z)
    (actualChartGeneratedVector432 a c target h z d) _ _ (hG z) hv out
  exact mul_le_mul (hQ z) hg (norm_nonneg _) ((norm_nonneg _).trans (hQ z))

/-- This is a true common basis envelope even if the chart
is chosen independently after (d,out), not only after d.
The entire positive sum of the envelope is controlled by
the common physical open/pair row caps and graph basis sum. -/
theorem actualChartPostWickPerBasisEnvelope_mass432
    (target:∀i,O i→Out)(wo:∀i,O i→ℝ)(wp:∀i j,P i j→ℝ)(h b s:ℝ)
    (hh:0<h)(hb:0<b)(ho:∀i p,0≤wo i p)(hp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (Q:ℝ)(gPrice:Finset Out→ℝ)(hQ:0≤Q)(hG:∀B,0≤gPrice B):
    (∑d:ActualSharedChartAssignment432 (O:=O)(P:=P),∑out:Finset Out,
      actualChartPostWickPerBasisEnvelope432 target wo wp h Q gPrice d out)≤
      Q*(∑B:Finset Out,gPrice B)*(s+2*(Real.sqrt b/h))^n:=by
  classical
  unfold actualChartPostWickPerBasisEnvelope432
  calc
    _≤∑d:ActualSharedChartAssignment432 (O:=O)(P:=P),
      Q*((∑B:Finset Out,gPrice B)*(∑C:Finset Out,
        actualGeneratedPerBasisEnvelope432 target wo wp h d C)):=by
      apply Finset.sum_le_sum
      intro d _
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (actualOldPositiveExteriorBasisProduct_mass432 _ _ hG
          (actualGeneratedPerBasisEnvelope_nonneg432 target wo wp h ho hp d)) hQ
    _=Q*(∑B:Finset Out,gPrice B)*(∑d:ActualSharedChartAssignment432 (O:=O)(P:=P),
      ∑C:Finset Out,actualGeneratedPerBasisEnvelope432 target wo wp h d C):=by
      simp_rw [Finset.mul_sum,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_left
      (actualGeneratedPerBasisEnvelope_mass432 target wo wp h b s hh hb ho hp hopen hpair)
      (mul_nonneg hQ (Finset.sum_nonneg fun B _=>hG B))

end
end Step17Source.Occupied.Marked
