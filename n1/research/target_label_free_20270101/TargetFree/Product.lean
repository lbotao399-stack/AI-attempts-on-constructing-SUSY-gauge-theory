import TargetFree.Profiles

/-! Product tests integrate every kernel continuous off the time diagonal.
No integrability or even a bound at the diagonal is needed. -/

namespace TargetFree
open Matrix
noncomputable section
open Paper TargetReconstruction MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap

abbrev Pair := Space × Space

def weight (f g : Test) (z : Pair) : ℂ := f z.1 * g z.2

variable {f g : Test}

theorem weight_support {z : Pair} (h : weight f g z ≠ 0) :
    z.1 ∈ tsupport f ∧ z.2 ∈ tsupport g := by
  rcases mul_ne_zero_iff.mp h with ⟨a,b⟩
  exact ⟨subset_tsupport f a,subset_tsupport g b⟩

theorem weight_compact (h : Separated f g) : HasCompactSupport (weight f g) :=
  HasCompactSupport.of_support_subset_isCompact (h.1.isCompact.prod h.2.1.isCompact)
    (fun _ e => weight_support e)

theorem ordered_support (h : Separated f g) {z : Pair} (hz : z ∈ tsupport (weight f g)) :
    z.2 3 < z.1 3 := by
  have p : tsupport (weight f g) ⊆ tsupport f ×ˢ tsupport g :=
    closure_minimal (fun _ e => weight_support e) ((isClosed_tsupport _).prod (isClosed_tsupport _))
  exact h.2.2 _ (p hz).1 _ (p hz).2

theorem weight_continuous (f g : Test) : Continuous (weight f g) :=
  (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)

theorem integrable_weighted (h : Separated f g) (F : Pair → ℂ)
    (hF : ∀ z : Pair, z.2 3 < z.1 3 → ContinuousAt F z) :
    Integrable (fun z => weight f g z * F z) (volume.prod volume) := by
  apply Continuous.integrable_of_hasCompactSupport _ ((weight_compact h).mul_right (f' := F))
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport (weight f g)
  · exact (weight_continuous f g).continuousAt.mul (hF _ (ordered_support h hz))
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t ht
    change 0 = weight f g t * F t
    rw [show weight f g t = 0 from ht,zero_mul]

variable {r : ℝ} {x y : Space}

theorem mass_one (hf : ProfileAt r x f) (hg : ProfileAt r y g) :
    (∫ z, weight f g z ∂volume.prod volume) = 1 := by
  simp only [weight]
  rw [integral_prod_mul (fun x => f x) (fun y => g y),hf.2.2,hg.2.2,one_mul]

theorem abs_mass_one (hf : ProfileAt r x f) (hg : ProfileAt r y g) :
    (∫ z, ‖weight f g z‖ ∂volume.prod volume) = 1 := by
  simp only [weight,norm_mul]
  rw [integral_prod_mul (fun x => ‖f x‖) (fun y => ‖g y‖),profile_norm hf,profile_norm hg,one_mul]

end
end TargetFree

#print axioms TargetFree.Pair
#print axioms TargetFree.weight
#print axioms TargetFree.weight_support
#print axioms TargetFree.weight_compact
#print axioms TargetFree.ordered_support
#print axioms TargetFree.weight_continuous
#print axioms TargetFree.integrable_weighted
#print axioms TargetFree.mass_one
#print axioms TargetFree.abs_mass_one
