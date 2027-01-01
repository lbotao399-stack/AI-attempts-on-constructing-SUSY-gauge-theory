import Su2Spatial.Cylinders

/-! The subsequence is outside the quantifiers over radius, number of
rows, coefficients, lifts, spin and color choices. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

def commonWords (r : ℕ → FixedRegulator) (m : ℝ) : Prop :=
  ∀ b k : ℕ, ∀ v : Fin k → CoverSlot, ∀ c : BoxScalar, cylinder b c → boundedBorel c →
    CauchySeq (fun n => testIntegral (r n) m
      (insertion (r n) (c (r n)) (fun _ j => boxRow (r n).geometry.n (v j))) Set.univ)

theorem common_subsequence (r : ℕ → FixedRegulator)
    (ht : ∀ j i, (r j).geometry.n.time = (r i).geometry.n.time)
    (hs : Tendsto (fun j => (r j).geometry.n.space) atTop atTop)
    (β m : ℝ) (hβ : ∀ n, (r n).beta = β) (hm : 0 < m) (hu : m ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ commonWords (r ∘ φ) m := by
  classical
  choose I hI h using cylinder_coordinates r ht hs
  choose f hf ha using h
  letI : ∀ b, Finite (I b) := hI
  letI : ∀ b, Fintype (I b) := fun _ => Fintype.ofFinite _
  obtain ⟨φ,hφ,hx⟩ := patch_subsequence r I f hf β m hβ hm hu
  refine ⟨φ,hφ,?_⟩
  intro b k v c hc hb
  obtain ⟨a,hma,ba,he⟩ := ha b c hc hb
  refine ((hx b k v a hma ba).tendsto_limUnder.congr' ?_).cauchySeq
  filter_upwards [hφ.tendsto_atTop.eventually he] with n hn
  simp only [patchWord,Function.comp_apply,show c (r (φ n)) = fun U => a (U ∘ f b (φ n))
    from funext hn]

end Thermal.Su2Construction
end
