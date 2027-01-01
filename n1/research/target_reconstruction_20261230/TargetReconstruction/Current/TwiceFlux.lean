import TargetReconstruction.Current.TwiceWard
import TargetReconstruction.Cone.Turn

/-!
# Fluxes beside a second varied field
-/

namespace TargetReconstruction.Current
open Complex MeasureTheory Filter Paper Function Cone Cone.Words
open scoped Topology
noncomputable section
namespace Twice
open Flux (hit)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {D D' : Module.End ℂ V} {J : Fin 4 → V}
open Cone.Turn Cone.Turn.Frame

/-- Inserting the normal coordinate continuously parametrizes the face. -/
theorem continuousFace (μ : Fin 4) (t : ℝ) : Continuous (face μ t) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
    (f := fun p : Face => (μ.insertNth t p : Fin 4 → ℝ)) ?_
  apply continuous_pi
  intro j
  refine Fin.succAboveCases μ ?_ (fun a => ?_) j
  · simp only [Fin.insertNth_apply_same]
    exact continuous_const
  · simp only [Fin.insertNth_apply_succAbove]
    exact continuous_apply a

/-- Smoothness away from insertions gives integrability on each compact face. -/
theorem sideIntegrable (E : RightAngles o G) (hx : Injective x)
    (J : Fin 4 → V) (u : Fin k → V) (c : Space) (μ : Fin 4) (t r : ℝ)
    (hp : ∀ p, c + face μ t p ∉ Set.range x) :
    IntegrableOn (side G J x u c μ t) (cube r) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply Continuous.continuousOn
  unfold side
  simp only [atPoint_eq]
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : ContinuousAt (fun z => c + face μ t z) p :=
    (continuous_const.add (continuousFace μ t)).continuousAt
  have hs := (Variation.smoothInsert (J := J) (u := u) E hx (hp p) μ).continuousAt
  have hd := hs.comp (f := fun z : Face => c + face μ t z) hc
  exact hd

/-- Integrating Ward over the faces gives a finite sum of unvaried current fluxes. -/
theorem boxWard (E : RightAngles o G) (h : ∀ μ, IsNull G (o.par (J μ) + J μ))
    (W : ∀ w, Apart w → wardSum o G D' w = 0)
    (hx : Injective x) (u : Fin k → V) (c : Space) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, boxFlux G (fun μ => D' (J μ)) c r x u =
      ∑ n, boxFlux G J c r x (hit o D' n u) := by
  filter_upwards [avoid x c, self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  simp only [box]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have pos := hr μ r (abs_of_pos hr')
  have neg := hr μ (-r) (by rw [abs_neg, abs_of_pos hr'])
  have e (t : ℝ) (ht : |t| = r) (p : Face) :
      side G (fun ν => D' (J ν)) x u c μ t p =
        ∑ n, side G J x (hit o D' n u) c μ t p := by
    simp only [side, atPoint_eq, insertWard W (h μ)
      (Fin.cons_injective_of_injective (hr μ t ht p) hx), Finset.mul_sum]
  simp only [e r (abs_of_pos hr'), e (-r) (by rw [abs_neg, abs_of_pos hr']),
    ← Finset.sum_sub_distrib]
  apply integral_finsetSum
  intro n _
  exact (sideIntegrable E hx J _ c μ r r pos).sub (sideIntegrable E hx J _ c μ (-r) r neg)

/-- Parity on the spectator labels reverses the flux of an odd current. -/
theorem boxParity (E : RightAngles o G) (h : ∀ μ, IsNull G (o.par (J μ) + J μ))
    (hx : Injective x) (u : Fin k → V) (c : Space) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, boxFlux G J c r x (o.par ∘ u) = -boxFlux G J c r x u := by
  filter_upwards [avoid x c, self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  rw [box, box, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e (t : ℝ) (ht : |t| = r) :
      side G J x (o.par ∘ u) c μ t p = -side G J x u c μ t p := by
    have hi := Fin.cons_injective_of_injective (hr μ t ht p) hx
    have eq : o.par ∘ (Fin.cons (J μ) u : Fin (k+1) → V) =
        Fin.cons (o.par (J μ)) (o.par ∘ u) := by
      funext n
      cases n using Fin.cases <;> simp
    have z := parG E hi (Fin.cons (J μ) u)
    rw [eq, oddFirst (h μ) hi] at z
    simp only [side, atPoint_eq, neg_eq_iff_eq_neg.mp z, mul_neg]
  simp only [e r (abs_of_pos hr'), e (-r) (by rw [abs_neg, abs_of_pos hr']),
    neg_sub_neg, neg_sub]

end Twice
end
end TargetReconstruction.Current
