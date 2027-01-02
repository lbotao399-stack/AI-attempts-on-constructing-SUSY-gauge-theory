import Su2Network.Conjugation

/-! Derivative norms at the original center and the actual ordered fine Pfaffian at real admitted endpoints. Only the displayed scalar error carries the volume. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {d : Window} {β m M : ℝ} {U : Config (n*3)}

theorem log_zero (U : Config (n*3)) (m : ℝ) : logarithm U m 0 = 0 := by
  simp [logarithm,Scalar.relative,move_zero,full_actual,Scalar.series,logTerm]

omit [NeZero n] in
theorem degree_zero {F : Chart n → ℂ} {b c : ℝ} (E : Expansion d F b c) :
    ∀ u : Chart n, homogeneous F 0 u = F 0 := by
  intro u
  rw [homogeneous_eq E]
  have he := (power_series E).coeff_zero (fun _ => u)
  exact he

theorem physical_power (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (t : Label (n*3) → ℝ) (ha : moveSU2 U t ∈ closure {V | gaugeDensity β V ≠ 0})
    {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ d.radius) (ht : ∀ a, |t a| ≤ r) :
    HasSum (fun k => homogeneous (logarithm U m) k (fun a => t a))
      ((vacuumLog (moveSU2 U t) m - vacuumLog U m : ℝ) : ℂ) ∧
    ‖((vacuumLog (moveSU2 U t) m - vacuumLog U m : ℝ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 4, homogeneous (logarithm U m) k (fun a => t a)‖ ≤
      Fintype.card (Slot (n*3)) * budget d M * (r/d.radius)^5 := by
  obtain ⟨E⟩ := logarithm_local h hm hM hd
  have hu : Inside r (fun a => (t a:ℂ)) := fun a => by simpa using ht a
  have hv : Inside d.radius (fun a => (t a:ℂ)) := fun a => (hu a).trans hs
  rw [← logarithm_physical e h ha hm hM hd hv (real_chart U t)]
  refine ⟨homogeneous_sum E hv,?_⟩
  have hb := value_error E 5 hr hs hu
  rw [show Finset.range 5 = insert 0 (Finset.Icc 1 4) by decide,Finset.sum_insert (by decide),
    degree_zero E,log_zero,zero_add] at hb
  exact hb

theorem uniform_vertices (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) (a : Label (n*3)) :
    AnalyticAt ℂ (logarithm U m) 0 ∧
    (∀ k : ℕ, (∑ v : Fin k → Label (n*3), ‖vertex (logarithm U m) v‖ *
       (if a ∈ List.ofFn v then Real.exp (d.rate/2 * extent (List.ofFn v)) else 0)) ≤
       k.factorial * (slotCost (d.rate/2) * budget d M) / d.radius^k) ∧
    Summable (fun k => rootedDegree (logarithm U m) (d.rate/2) a k * d.radius^k) ∧
    (∑' k, rootedDegree (logarithm U m) (d.rate/2) a k * d.radius^k) ≤
      slotCost (d.rate/2) * budget d M ∧
    ∀ r, 0 ≤ r → r ≤ d.radius →
      (∑' j, rootedDegree (logarithm U m) (d.rate/2) a (j+5) * r^(j+5)) ≤
        slotCost (d.rate/2) * budget d M * (r/d.radius)^5 := by
  obtain ⟨E⟩ := logarithm_local h hm hM hd
  exact ⟨(power_series E).analyticAt,rooted_derivative E a,
    (rooted_budget E a).1,(rooted_budget E a).2,fun _ hr hs => (first_four E a hr hs).2⟩

end XuGap.Su2Construction.Network
end
