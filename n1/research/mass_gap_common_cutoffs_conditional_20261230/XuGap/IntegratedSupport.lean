import XuGap.Spectrum

/-!
# The same lower bound on a direct integral

The decomposition is used only for spectral measures of individual
vectors. A countable subcover suffices even when the Hilbert space
and the set of observables defining the support are not countable.
-/
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal
namespace XuGap
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [SecondCountableTopology V] {H : Type*}

theorem support_null (μ : H → Measure (ℝ × V)) (S : Set (ℝ × V))
    (h : ∀ p ∈ S, p ∉ jointSupport μ) (v : H) : μ v S = 0 := by
  have a : ∀ p : S, ∃ U : Set (ℝ × V), IsOpen U ∧ p.val ∈ U ∧ μ v U = 0 := by
    intro p
    have b := h p.val p.property
    unfold jointSupport at b
    simp only [mem_setOf_eq] at b
    push_neg at b
    obtain ⟨U,hU,hp,hv⟩ := b
    exact ⟨U,hU,hp,hv v⟩
  choose U ho hu hz using a
  obtain ⟨I,hI,e⟩ := isOpen_iUnion_countable U ho
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hI).mpr fun p _ => hz p)
  rw [e]
  exact fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hu ⟨p,hp⟩⟩

theorem integrated_mass {Λ : Type*} [MeasurableSpace Λ] (ν : Measure Λ)
    {G : Λ → Type*} (μ : ∀ l, G l → Measure (ℝ × V)) (ρ : H → Measure (ℝ × V))
    {d : ℝ}
    (gap : ∀ᵐ l ∂ν, ∀ p ∈ jointSupport (μ l), p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)
    (disintegrate : ∀ v, ∃ a : ∀ l, G l, ∀ S, IsOpen S →
      ρ v S = ∫⁻ l, μ l (a l) S ∂ν) :
    ∀ p ∈ jointSupport ρ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 := by
  intro p hp
  by_contra! hx
  let U := {q : ℝ × V | q ≠ 0 ∧ q.1^2 - ‖q.2‖^2 < d^2}
  have hf : Continuous (fun q : ℝ × V => q.1^2 - ‖q.2‖^2) := by fun_prop
  have hu : IsOpen U := isOpen_ne_fun continuous_id continuous_const |>.inter
    (isOpen_lt hf continuous_const)
  obtain ⟨v,hv⟩ := hp U hu hx
  obtain ⟨a,e⟩ := disintegrate v
  apply hv
  rw [e U hu]
  refine Eq.trans (lintegral_congr_ae (g := fun _ => 0) ?_) lintegral_zero
  filter_upwards [gap] with l hl
  exact support_null (μ l) U (fun q hq h => (hl q h).elim hq.1 (not_le_of_gt hq.2)) (a l)

#print axioms XuGap.support_null
#print axioms XuGap.integrated_mass
end XuGap
