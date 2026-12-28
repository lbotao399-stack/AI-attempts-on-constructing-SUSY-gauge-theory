import XuGap.Initial
import XuGap.InnerMotion

/-!
# Finite parts after continuous cutoff evaluation

Use a common weighted norm for the radial words, with a possibly
different weaker space for the unvaried word. Only the cutoff
observations of the OPE are compared to the actual separated fields.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000


variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ G] [CompleteSpace G]


theorem Compose.radial_evaluation (F : FinitePart) (A : WilsonWord E)
    (L : E →L[ℂ] G) {f : ℝ → G} (h : ∀ t, 0 ≤ t → L (A.field t) = f t) :
    F.HasValue (fun b => ∫ t in (0:ℝ)..b, f t) (L (A.integrated F)) := by
  refine ((A.radial F).map L).congr ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  rw [← L.intervalIntegral_comp_comm (A.field_local hb)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hb] at ht
  exact h t ht.1

theorem Compose.evaluated_initial (F : FinitePart) (U : WilsonWord W)
    (N M : WilsonWord E) (A : W →L[ℂ] G) (L : E →L[ℂ] G)
    (P Q : G →L[ℂ] G) (f n m : ℝ → G) {X : G}
    (hf : ∀ᶠ t in atTop, A (U.field t) = f t)
    (hn : ∀ t, 0 ≤ t → L (N.field t) = n t)
    (hm : ∀ t, 0 ≤ t → L (M.field t) = m t)
    (integral : ∀ b, 0 ≤ b → X = f b +
      (P (∫ t in (0:ℝ)..b, n t) + Q (∫ t in (0:ℝ)..b, m t))) :
    X = A (U.localPart F) + (P (L (N.integrated F)) + Q (L (M.integrated F))) := by
  have hu := ((U.point F).map A).congr hf
  have hN := (radial_evaluation F N L hn).map P
  have hM := (radial_evaluation F M L hm).map Q
  refine (F.constant _).unique ((hu.add (hN.add hM)).congr ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact (integral b hb).symm

#print axioms XuGap.Compose.radial_evaluation
#print axioms XuGap.Compose.evaluated_initial
end XuGap
