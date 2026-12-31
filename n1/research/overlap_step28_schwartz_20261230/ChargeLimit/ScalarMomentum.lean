import ChargeLimit.ScalarSpeed
import ChargeLimit.SpatialUnique

/-! Closed-cone momentum for every nonzero scalar step. The
finite-difference bound holds in every direction, so the spatial
norm, including directions off the coordinate axes, is controlled. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
namespace ScalarStep
variable {s t : ℝ}

variable {z : ℝ → Three → ℂ}

namespace Sample
variable (h : Sample z) (hp : 0 < timer z 1)
include h hp

lemma combine :
    ∃ p : Fin 4 → ℝ, p 3 = level z ∧ ∀ a, ratio z a = exp (I * spacePair p a) := by
  choose q _ hq using fun i => h.frequency hp (spatialAxis i)
  let p := Fin.snoc (α:=fun _ : Fin 4 => ℝ) (fun i => -q i) (level z)
  have he (i : Fin 3) : -p i.castSucc = q i := by
    simp [p]
  refine ⟨p,Fin.snoc_last _ _,fun a => ?_⟩
  have hs (S : Finset (Fin 3)) : ratio z (∑ i ∈ S, a i • spatialAxis i) =
      exp (I * ((∑ i ∈ S, -p i.castSucc * a i : ℝ) : ℂ)) := by
    induction S using Finset.induction_on with
    | empty => simp [h.unit hp]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,h.add hp,hq,ih,ofReal_add,mul_add,
        exp_add,he,ofReal_mul,← mul_assoc]
  have ha : (∑ i, a i • spatialAxis i) = a := by
    ext i
    simp [spatialAxis,Pi.single_apply]
  specialize hs Finset.univ
  rw [ha,← pair_sum] at hs
  exact hs

theorem momentum : ∃ p, cone p ∧ ∀ t, 0 < t → ∀ a, z t a = spatialPhase p t a := by
  obtain ⟨p,ht,he⟩ := h.combine hp
  refine ⟨p,cone_of_speed (ht.symm ▸ h.nonnegative) ?_,?_⟩
  · intro a
    obtain ⟨r,hr,hg⟩ := h.frequency hp a
    have hu : spacePair p a = r := by
      apply scalar_unique
      intro t
      specialize hg t
      rwa [he,pair_scale,mul_comm t,ofReal_mul,← mul_assoc] at hg
    rwa [hu,ht]
  intro t hs a
  rw [h.split hp hs,he,h.delay hp hs,spatialPhase,ht]

end Sample

theorem classify (h : Sample z) : (∀ t, 0 < t → ∀ a, z t a = 0) ∨
    ∃ p, cone p ∧ ∀ t, 0 < t → ∀ a, z t a = spatialPhase p t a := by
  rcases (h.clock.range 1 one_pos).1.eq_or_lt with he|he
  · exact .inl fun _ ht => h.silent he.symm ht
  exact .inr (h.momentum he)

end ScalarStep
end ChargeLimit.Heat
