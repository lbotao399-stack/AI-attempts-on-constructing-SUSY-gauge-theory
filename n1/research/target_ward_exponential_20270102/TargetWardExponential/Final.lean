import TargetWardExponential.Subfamily
import TargetWardExponential.Vacuum
import TargetWardExponential.Loss
import TargetWardExponential.Price
import TargetWardExponential.Iteration
import TargetWardExponential.Odd

/-! One solution across all finite ordered rosters, profiles and exteriors. Numerical coefficients come from diagonal distributions on joint tests and the marked operations retain the signs of all distinct occurrences. -/

namespace TargetWardExponential
noncomputable section
open MeasureTheory Filter Finset Topology
open scoped ContDiff ComplexOrder
open TargetGradedClusters TargetPlaneJets TargetContactJets
variable {ι : Type*} {d : ι → ℕ} {R : Type*}
variable {G : Type*} [Group G] [Fintype G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem from_measurements (V : Type*) (F : Ω → (i : ι) → Frame (d i)) :
    ∃ c : (x : Ω) → (i : ι) → Choice (F x i),
      ∀ M : ReadingsOn V F, Admissible μ c M →
      (∀ i, d i = 0 →
        Integrable (fun x => (M x i).joint 0 (M x i).χ) μ ∧
          (∫ x, (M x i).joint 0 (M x i).χ ∂μ) = 0) →
      ∀ (system : R → Row d) (ρ : G →* Module.End ℝ (Data d))
        (σ : G → Module.End ℝ (Output system)),
        Symmetric system ρ σ → Smeared μ system (transforms M) →
        ∃ u : Data d, Solution system ρ u ∧
          ∀ (J : Type*) [LinearOrder J] [Fintype J] (p : J → Bool)
            (K : Sheet d J), EvenTests p K →
            let U := numbers K u
            ∀ Z : Table J, changeBy p (-U) (changeBy p U Z) = Z ∧
              (∀ s : Finset J, s.card < 2 → changeBy p U Z s = Z s) ∧
              (∀ L S A b, Marked p L A → Disjoint L S →
                Registered p K system L S A b → Ward p L S A b Z →
                Agree S (act p L A (changeBy p U Z)) 0) ∧
              (∀ i j k S, i ∉ S → j ∉ S → Paired p K i j k S →
                Agree S (mark p i Z) (mark p j Z) →
                Agree S (mark p i (changeBy p U Z) - mark p j (changeBy p U Z))
                  (conv p (loss p K u j k) (changeBy p U Z))) ∧
              (∀ S xs, freshOn p xs S →
                Agree S (repeated p (changeBy p U Z) xs)
                  (changeBy p U (adjusted p U Z xs))) ∧
              (∀ (θ : J ↪ J) (S : Finset J), Mirror p θ S →
                Within θ S K → Conjugates θ S K ρ →
                ((kernel θ S (changeBy p U Z)).PosSemidef ↔ (kernel θ S Z).PosSemidef) ∧
                (kernel θ S (changeBy p U Z)).rank = (kernel θ S Z).rank) := by
  obtain ⟨c,g⟩ := from_array (R:=R) (G:=G) (μ:=μ) V F
  refine ⟨c,?_⟩
  intro M a h system ρ σ t e
  obtain ⟨u,w⟩ := g M a h system ρ σ t e
  refine ⟨u,w,?_⟩
  intro J _ _ p K b U Z
  have n := no_small K w.1
  have z := cluster_empty n
  have v := even_tests p b u
  exact ⟨restored p Z z v,small_word p Z n,fun _ _ _ _ => from_solution p w b,
    fun _ _ _ _ q r y => lost_band p q r y b w.1,
    fun _ xs => repetition p z v Z xs,
    fun _ _ m l j => reflected_words p w b m l j Z⟩

end
end TargetWardExponential

#print axioms TargetWardExponential.from_measurements
