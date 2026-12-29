import D4Bridge.SelectedSectors

/-! Under the lower-tail condition, one sequence works for every subsequent choice of countably many cuts and for any compatible local comparison on the selected sequence. No absolute continuity against a vacuum configuration law is assumed. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.MagneticMixedDerivatives947 (MagCoord)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (e D : ℕ → ℕ → Ω → ℝ) (θ : ℝ) (hθ : 0 < θ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (me : ∀ i j, Measurable (e i j)) (md : ∀ i j, Measurable (D i j))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j,
      (∫⁻ x, ENNReal.ofReal |e i j x| ∂μ) ≤ ENNReal.ofReal ε)
    (expCost : ∀ i j, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * D i j x)) ∂μ) ≤ C)
    (P : Set ℕ) (live : ∃ᶠ i in atTop, i ∈ P)

include hθ hC me md small expCost live in
theorem tail_threshold (S : Ω → MagneticScales) (A : ∀ x, Boxes (S x))
    (l : ℕ → ℕ) (hl : StrictMono l) (f g : MagCoord → ℝ)
    (tails : smallLowerTails μ P (fun i k x => commonWeight ((A x).fixed (l i) k) f g))
    (hf : cutProfiles f g) (hg : commonBox f g)
    (hp : ∀ x, 0 < profileValue (S x) f g) :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ u φ : ℕ → ℕ, StrictMono u ∧ StrictMono φ ∧
      (∀ n, u n ∈ P) ∧ (∀ j, Tendsto (fun n => e (u n) j x) atTop (𝓝 0)) ∧
      (∀ n j, D (u n) j x ≤ (Real.log B + Real.log (((j:ℝ)+1)*(j+2))) / θ) ∧
      ∃ r : ℝ, 0 < r ∧
      ∀ (I : Type) [Countable I] (z : I → ContinuousMap UnitBox ℝ) (hz : ∀ i, 0 ≤ z i),
        ∃ K : CutLimits (A x) (l ∘ u) hz, (∃ η : ℕ → ℕ, StrictMono η ∧ K.φ = φ ∘ η) ∧
          (∀ t, Even (K.readAt t).side) ∧
          Tendsto (fun t => (K.readAt t).spacing) inOrder (𝓝 0) ∧
          Tendsto (fun t : ℕ × ℕ => (3:ℝ)^(l (u (K.ψ t.1)))) inOrder atTop ∧
          (∀ᶠ t in inOrder, r ≤ commonWeight (K.readAt t) f g) ∧
          selectedSectors K.readAt f g r := by
  filter_upwards [physical_tail_cutoffs μ e D θ hθ C hC me md small expCost P live
    S A l hl f g tails] with x hx
  obtain ⟨B,hB,u,φ,hu,hφ,hP,he,hd,r,hr,h⟩ := hx
  refine ⟨B,hB,u,φ,hu,hφ,hP,he,hd,r,hr,?_⟩
  intro I _ z hz
  obtain ⟨K,form,ev,sp,per,lo⟩ := h I z hz
  exact ⟨K,form,ev,sp,per,lo,selected_sectors _ ev hf hg (hp x) hr lo⟩

#print axioms XuGap.NativeSchwartz.tail_threshold
end XuGap.NativeSchwartz
