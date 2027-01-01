import FrozenIntegral.Law

/-! Keep the frame-dependent probabilities inside the density. Each retained roster has mass one under the complete finite reference law. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m : ℕ} {I J B T : Type} [Fintype I] [Fintype B] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq B] [Nonempty J] [Nonempty T]
    [MeasurableSpace J] [MeasurableSpace T] [MeasurableSingletonClass J] [MeasurableSingletonClass T]

open SeedBudget (Density likelihood normalized)
variable (s : Finset (I ⊕ B)) (frame : I → Density J) (bond : (I → J) → B → Density T)

theorem tag_mass :
    (∫ x : (I → J) × (B → T), (∏ k ∈ s, likelihood frame bond x.1 x.2 k)
      ∂(uniform (I → J)).prod (uniform (B → T))) = 1 := by
  haveI := unit (I → J)
  haveI := unit (B → T)
  rw [integral_prod _ (by simp)]
  simp only [uniform_integral]
  exact normalized frame bond s

theorem total (fr : Finset (Link m))
    (d : (fr → SU2) → I → Density J) (u : (fr → SU2) → (I → J) → B → Density T)
    (md : ∀ i j, Measurable (fun y => (d y i).read j))
    (mu : ∀ a e j, Measurable (fun y => (u y a e).read j)) :
    (∫ x, (∏ k ∈ s, likelihood (d x.1) (u x.1) x.2.1 x.2.2 k) ∂law fr I J B T) = 1 := by
  haveI := unit (I → J)
  haveI := unit (B → T)
  haveI := probability (I:=I) (J:=J) (B:=B) (T:=T) fr
  let f := fun x : (fr → SU2) × (I → J) × (B → T) =>
    ∏ k ∈ s, likelihood (d x.1) (u x.1) x.2.1 x.2.2 k
  have mf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro x
    refine Finset.measurable_fun_prod _ fun k _ => ?_
    cases k with
    | inl i => exact md i (x.1 i)
    | inr e => exact mu x.1 e (x.2 e)
  have hi : Integrable f (law fr I J B T) := by
    refine (integrable_const ((max (Fintype.card J) (Fintype.card T) : ℝ)^s.card)).mono'
      mf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have h := SeedBudget.likelihood_charge (d x.1) (u x.1) x.2.1 x.2.2
    unfold f
    rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => (h k).1),← Finset.prod_const]
    exact Finset.prod_le_prod (fun k _ => (h k).1)
      (fun k _ => by simpa only [Nat.cast_max] using (h k).2)
  change (∫ x, f x ∂law fr I J B T) = 1
  unfold law at hi ⊢
  rw [integral_prod _ hi]
  simp only [f,tag_mass]
  simp

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.tag_mass
#print axioms XuGap.FrozenIntegral.total
