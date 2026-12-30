import ToVKForm
import FdTraceTests
import OddFaces

/-! Each compact spatial slice sees a continuous scalar functional of time. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {τ : ℝ} {ρ : E4 → ℂ} {d : ℝ → SpaceTest →ₗ[ℂ] ℂ}

theorem slice_cont (c : ContinuousOn ρ (band τ))
    (e : ∀ t ∈ Ioo 0 τ, ∀ g : SpaceTest, HasCompactSupport g →
      d t g = ∫ y, g y * ρ (planeEmbed y + clock t))
    (g : SpaceTest) (hg : HasCompactSupport g) : ContinuousOn (fun t => d t g) (Ioo 0 τ) := by
  have k : ContinuousOn (fun t => ∫ y, g y * ρ (planeEmbed y + clock t)) (Ioo 0 τ) := by
    refine continuousOn_integral_of_compact_support
      (f := fun t y => g y * ρ (planeEmbed y + clock t)) (k := tsupport g) hg ?_ ?_
    · exact (g.continuous.comp continuous_snd).continuousOn.mul (c.comp
        ((planeEmbed.continuous.comp continuous_snd).add
          (clock_cont.comp continuous_fst)).continuousOn (fun _ h => in_band h.1 _))
    intro t y _ hy
    have a : g y = 0 := not_not.mp fun u => hy (subset_tsupport g u)
    simp only [a,zero_mul]
  exact k.congr fun t ht => e t ht g hg

theorem in_support {f : Test} (p : ∀ x : E4, f x ≠ 0 → 0 < x 0 ∧ x 0 < τ) :
    tsupport f ⊆ band τ := by
  have c : Continuous (fun x : E4 => x 0) := by fun_prop
  exact closure_minimal (fun x hx => ⟨(p x hx).1.le,(p x hx).2.le⟩)
    (isClosed_Icc.preimage c)

theorem available {f : Test} (k : HasCompactSupport f) (p : tsupport f ⊆ band τ)
    (c : ContinuousOn ρ (band τ)) : Integrable (fun x => f x * ρ x) :=
  (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left f ρ).trans (subset_tsupport _))).mp
      ((f.continuous.continuousOn.mul (c.mono p)).integrableOn_compact k)

theorem sliced (e : ∀ t ∈ Ioo 0 τ, ∀ g : SpaceTest, HasCompactSupport g →
      d t g = ∫ y, g y * ρ (planeEmbed y + clock t))
    (f : Test) (k : HasCompactSupport f) (p : ∀ x : E4, f x ≠ 0 → 0 < x 0 ∧ x 0 < τ) :
    (fun t => if 0 < t ∧ t < τ then d t (spatialSlice t f) else 0) =
      fun t => ∫ y, f (planeEmbed y + clock t) * ρ (planeEmbed y + clock t) := by
  funext t
  split_ifs with j
  · rw [e t j (spatialSlice t f) (trace_compact (OddLocal.compact_tr _ k _))]
    simp_rw [slice_apply]
  have z (y : Fin 3 → ℝ) : f (planeEmbed y + clock t) = 0 := by
    refine not_not.mp fun u => j ?_
    simpa only [PiLp.add_apply,embed_zero,clock_component,zero_add] using p _ u
  simp only [z,zero_mul,integral_zero]

#print axioms GapWords.slice_cont
#print axioms GapWords.in_support
#print axioms GapWords.available
#print axioms GapWords.sliced
end GapWords
