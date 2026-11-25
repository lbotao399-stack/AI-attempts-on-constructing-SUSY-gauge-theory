-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonLimitDiagonal
import OctoberEndpoints

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills Filter MeasureTheory
open scoped Topology

/-- On two accepted refinements of the same Wilson law, a common cofinal
    volume subsequence identifies every mixed, unselected separated moment. -/
theorem public_wilson_common_moments {g : GaugeGroup} {C : WilsonFamily g}
    {p q : ℕ → ℕ} {T U : Hierarchy C} (left : T.Properties p) (right : U.Properties q)
    (f h : ℕ → ℕ) (hf : Tendsto f atTop atTop) (hh : Tendsto h atTop atTop)
    (same : ∀ᶠ k in atTop, p (f k) = q (h k))
    {n : ℕ} (v : Fin n → C.Token) :
    Set.EqOn (T.correlation none (T.project ∘ v)) (U.correlation none (U.project ∘ v))
      (WilsonFamily.separated n) :=
  public_wilson_limit_unique C p q f h hf hh same left.wilson right.wilson v
    (left.reconstruction.smooth none _).continuousOn
    (right.reconstruction.smooth none _).continuousOn

/-- The three reconstructed public conclusions and a common finite-regulator
    realization of every prescribed countable list, on the same hierarchy. -/
theorem public_wilson_diagonal_ope (g : GaugeGroup) (hg : g.IsSimple) :
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ T.Contacts ∧ YMReview.OPE.CommonOPE T ∧
          ∀ (n : ℕ → ℕ) (v : ∀ j, Fin (n j) → C.Token) (t : ∀ j, WilsonFamily.SeparatedTest (n j)),
          ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ M : ℕ → ℕ, (∀ᶠ k in atTop, N k ≤ M k) →
            ∀ j, Tendsto (fun k => C.smear (M k) (p (q k)) (v j) (t j)) atTop
              (𝓝 (∫ x, t j x * T.correlation none (T.project ∘ v j) x)) := by
  obtain ⟨C,reg,orders⟩ := public_with_contacts g hg
  refine ⟨C,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,T,properties,contacts,ope⟩ := orders p hp
  exact ⟨q,hq,T,properties,contacts,ope,public_wilson_diagonal C properties.wilson⟩

end OctoberRecovery
#print axioms OctoberRecovery.public_wilson_common_moments
#print axioms OctoberRecovery.public_wilson_diagonal_ope
