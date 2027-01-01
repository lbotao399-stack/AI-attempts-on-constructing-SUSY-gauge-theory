import TargetContactJets.Transfer

/-! The row may involve conjugation, and separate terms of the row may fail to be integrable or even measurable. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E : (Ω → ℂ) →ₗ[ℂ] ℂ}
theorem orient_average (e : Evaluates μ E) (b : Bool) (f : Ω → ℂ) :
    orient b (E f) = E (fun x => orient b (f x)) := by
  cases b with
  | false => rfl
  | true => exact (e.2 f).symm

theorem atom_average (e : Evaluates μ E) (W : Ω → Functions d) (a : Atom d m)
    (h : ℤ) (p : Chart (4*m)) :
    numberTerm a (selected E W) h p = E (fun x => numberTerm a (read (W x)) h p) := by
  unfold numberTerm
  simp only [apply_cut,read_cut]
  rw [← multiply,orient_average e]

theorem row_average (e : Evaluates μ E) (W : Ω → Functions d) (r : Row d)
    (p : Chart (4*r.inputs)) :
    value r (selected E W) p = E (fun x => value r (read (W x)) p) := by
  unfold value
  rw [finite E _ (fun j x => numberTerm (r.terms j) (read (W x)) r.budget p)]
  exact Finset.sum_congr rfl fun j _ => atom_average e W _ _ _

def Holds (μ : Measure Ω) (W : Ω → Functions d) (r : Row d) :=
  (∀ᵐ x ∂μ, Smooth r (W x)) ∧
  ∀ p : Chart (4*r.inputs), ∀ᵐ x ∂μ,
    ∀ᶠ t : ℝ in 𝓝 0, raw r (W x) (t • p) = r.rhs (t • p)

theorem simultaneously [IsProbabilityMeasure μ] {W : Ω → Functions d}
    (h : Centered μ W) :
    ∃ u : Data d, NoSingleton u ∧
      ∀ r : Row d, Holds μ W r → ∀ p, value r u p = r.rhs p := by
  obtain ⟨E,e⟩ := extension μ
  refine ⟨selected E W,selected_singletons E e h,?_⟩
  intro r v p
  rw [row_average e]
  apply ae_value e
  filter_upwards [v.1,v.2 p] with x s t
  exact transfer r (W x) s p t

end
end TargetContactJets

#print axioms TargetContactJets.orient_average
#print axioms TargetContactJets.atom_average
#print axioms TargetContactJets.row_average
#print axioms TargetContactJets.Holds
#print axioms TargetContactJets.simultaneously
