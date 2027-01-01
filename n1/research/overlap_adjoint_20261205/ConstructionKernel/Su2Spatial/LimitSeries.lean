import Su2Spatial.LimitDefect

/-! Summation commutes with both limits and the same estimate applies to all smearings. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

variable {R : ℕ → ℕ → FixedRegulator} {β : ℝ}

theorem commonThermal.smear (hc : commonThermal R m) (hs : spatialFamily R β m)
    (hm : 0 < m) (hu : m ≤ 1) {F : Fin k → BoxTest} (hf : ∀ i, cellTest b (F i)) :
    ∃ B : Fin k → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ h : (Fin k → ℤ) → ℂ, Summable (fun t => ‖h t‖) →
        let P : BoxTest := fun s => smearTime s (fun i => F i s) h
        HasSum (fun t => h t * zeroTemperature R m (fun s => timeWord s (fun i => F i s) t))
          (zeroTemperature R m P) ∧
        ‖zeroTemperature R m P‖ ≤ (∑' t, ‖h t‖) * ∏ i, B i ∧
        Tendsto (fun t => spatialRead (R t) m P) atTop (𝓝 (zeroTemperature R m P)) := by
  letI := nested_nontrivial
  choose B hB hb using fun i => (hf i).cost m
  refine ⟨B,hB,?_⟩
  intro h hh P
  let w := fun t => zeroTemperature R m (fun s => timeWord s (fun i => F i s) t)
  let s := fun p : ℕ × ℕ => R p.1 p.2
  have h1 : ∀ᶠ p in (atTop : Filter ℕ).curry (atTop : Filter ℕ),
      ∀ i, testNorm (s p) m (F i (s p)) ≤ B i :=
    (eventually_curry_iff.mpr (hs.large b)).mono fun _ hp i => hb i _ hp
  have hw : ∀ t, Tendsto (fun p => testIntegral (s p) m
      (timeWord (s p) (fun i => F i (s p)) t) Set.univ) (atTop.curry atTop) (𝓝 (w t)) := by
    intro t
    obtain ⟨d,hf'⟩ := cellTest.times F t hf
    exact hc.joint hs (P:=fun s => timeWord s (fun i => F i s) t) hf'
  have hi : ∀ t, Tendsto (fun j => testIntegral (R t j) m (P (R t j)) Set.univ)
      atTop (𝓝 (spatialRead (R t) m P)) := by
    intro t
    obtain ⟨_,_,hx⟩ := (hs.words t).smear hm hu (hs.time t) (hs.inner t)
      (F:=F) (fun i => (hf i).spatial)
    exact (hx h hh).2.2
  apply series_lift (y:=fun t => spatialRead (R t) m P)
  obtain ⟨ha,hb',hd⟩ := time_series_limit (J:=ℕ × ℕ) (k:=k) (s:=s)
    (L:=atTop.curry atTop) (F:=F) (h:=h) (B:=B) (w:=w) hm hu
    (fun i r => (hf i).spatial.finite r m) h1 hw hh
  exact ⟨ha,hb',(nested_limit hi).mpr hd⟩

end Thermal.Su2Construction
end
