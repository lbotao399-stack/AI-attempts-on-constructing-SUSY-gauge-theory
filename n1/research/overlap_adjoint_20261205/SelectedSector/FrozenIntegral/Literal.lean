import FrozenIntegral.Normalize

/-! Expose the inner signed jet, then both finite tag sums and the full frozen Haar integral in the differentiated coefficient. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m : ℕ} {I J B T : Type} [Fintype I] [Fintype B] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq B] [Nonempty J] [Nonempty T]
    [MeasurableSpace J] [MeasurableSpace T] [MeasurableSingletonClass J] [MeasurableSingletonClass T]
open OrderedLinks (successive regular)
variable (fr : Finset (Link m))
    {m₀ n : ℕ} {Z : Config m₀} {v : Fin n → Link m₀ → Fin 3 → ℝ}
    {Out : Type} [Fintype Out] {ι : Type} [Fintype ι] {b : ℝ≥0∞}
    {U : ((fr → SU2) × (I → J) × (B → T)) → Out → Config m₀ → ℂ}
    {G : ((fr → SU2) × (I → J) × (B → T)) → Out → (ι → ℝ) → ℂ}

theorem literal (e : Paid (law fr I J B T) U G v Z b) (i : Out) :
    successive 1 (average (law fr I J B T) U i) v Z =
      orderedMean fr (fun ω => ∫ z, G ω i z) :=
  (e.1 i).2.2.2.trans (evaluate fr _ (e.1 i).2.2.1)

omit [Nonempty J] [Nonempty T] [MeasurableSingletonClass J] [MeasurableSingletonClass T] in
theorem at_zero {P : ∀ k : ℕ, (Fin k → Link m₀ → Fin 3 → ℝ) → Config m₀ → Prop}
    (h : Along P v Z) : Along P (0 : Fin 0 → Link m₀ → Fin 3 → ℝ) Z := by
  induction n generalizing Z with
  | zero => rwa [← Subsingleton.elim v (0 : Fin 0 → Link m₀ → Fin 3 → ℝ)]
  | succ n ih =>
    rw [Along] at h
    simpa only [turn_origin] using ih h.self_of_nhds.2

theorem zero {p : ℕ → ℝ≥0∞} (h : Along (point U p) v Z) (i : Out) :
    average (law fr I J B T) U i Z = orderedMean fr (fun ω => U ω i Z) := by
  haveI := probability (I:=I) (J:=J) (B:=B) (T:=T) fr
  have v₀ := (exchange (law fr I J B T) (admitted (at_zero h) i)).2.1
  simp only [successive] at v₀
  exact evaluate fr _ v₀

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.literal
#print axioms XuGap.FrozenIntegral.at_zero
#print axioms XuGap.FrozenIntegral.zero
