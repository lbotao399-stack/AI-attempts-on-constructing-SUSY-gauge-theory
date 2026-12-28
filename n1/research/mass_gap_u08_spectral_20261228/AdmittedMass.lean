import XuGap.NearTuple

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The total variation on the unmodified in-domain source rows

Off the admitted set, even nonmeasurable choices of representative
produce the same zero contributions.
-/

open MeasureTheory Filter Topology

variable (r : XuGap.ActualU1FiniteRegulator) {xs ys : List (SourceRow r)}

theorem mass_congr (e : agreesOnSupport r xs ys)
    (W : Family r) {m : TupleMark r} {H : ℝ} (h : tupleCap r m H) (l : List (SourceRow r)) :
    markedMass r W m xs l = markedMass r W m ys l := by
  funext U
  by_cases a : gaugeDensity r.beta U = 0
  · have z : ∀ zs, markedMass r W m zs l U = 0 := by
      intro zs
      have t := mass_le r W h zs l U
      rw [multi_zero r _ _ _ a,mul_zero] at t
      exact le_antisymm t (mass_nonneg r _ _ _ _ _)
    rw [z,z]
  rw [markedMass,markedMass,e U a]

theorem massIntegral_congr (e : agreesOnSupport r xs ys)
    (W : Family r) {m : TupleMark r} {H : ℝ} (h : tupleCap r m H)
    (l : List (SourceRow r)) (S : Set r.gaugeConfig) :
    massIntegral r W m xs l S = massIntegral r W m ys l S := by
  rw [massIntegral,massIntegral,mass_congr r e W h]

variable {W : Family r} (w : FiniteReading r (weighted r W))
  (q : XuGap.ActualU1FiniteSourceRequest r) (d : InDomain r q)
  (S : Set r.gaugeConfig)

include w d

theorem admitted_mass {m : TupleMark r} {H : ℝ} (a : tupleBorel r m) (b : tupleCap r m H) :
    IntegrableOn (markedMass r W m (occurrences q) []) S (linkMeasure r.geometry.n) ∧
    ‖tupleIntegral r W m (occurrences q) [] S‖ ≤ massIntegral r W m (occurrences q) [] S := by
  obtain ⟨ys,_,hy,e⟩ := representative_rows r (occurrences_domain d)
  obtain ⟨L,c⟩ := continuous_cap r hy
  have p : rowSetBorel ys := fun y t => (hy y t).measurable
  have u := (mass_price r w a b p (fixed_borel [])
    (general_tensor_integral r w p c [] S).1).1
  rw [mass_congr r e W b,massIntegral_congr r e W b,tupleIntegral,tuple_congr r e W b]
  exact ⟨u,signed_le_mass r w a p (fixed_borel []) u⟩

theorem admitted_near_limit :
    Tendsto (fun t => massIntegral r W (nearMark r t) (occurrences q) [] S) (𝓝 0) (𝓝 0) := by
  obtain ⟨ys,_,hy,e⟩ := representative_rows r (occurrences_domain d)
  obtain ⟨L,c⟩ := continuous_cap r hy
  have p : rowSetBorel ys := fun y t => (hy y t).measurable
  have h := near_mass_limit r w p (fixed_borel []) (general_tensor_integral r w p c [] S).1
  exact h.congr' (Eventually.of_forall fun _ =>
    (massIntegral_congr r e W (hit_cap r _) [] S).symm)

#print axioms XuGap.OriginalMeasure.Occupied.mass_congr
#print axioms XuGap.OriginalMeasure.Occupied.massIntegral_congr
#print axioms XuGap.OriginalMeasure.Occupied.admitted_mass
#print axioms XuGap.OriginalMeasure.Occupied.admitted_near_limit

end XuGap.OriginalMeasure.Occupied
