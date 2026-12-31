import ChargeLimit.StepUnique

/-! An entirely Euclidean criterion for the spatial heat steps
of a unitary space-time representation with forward spectrum. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}
variable {J : ℝ → Three → EndOp E}

open Physical

omit [CompleteSpace E] in
lemma Flow.spatial_join (K : Flow E) (hs : 0 < s) (ht : 0 < t) (a b : Three) :
    K.spatial (s+t) (a+b) = K.spatial s a * K.spatial t b := by
  change K.move (s+t) (point (a.ofLp + b.ofLp)) =
    K.move s (point a.ofLp) * K.move t (point b.ofLp)
  rw [K.move_mul hs ht,point_add]

lemma Nondegenerate.spatial_star (h : Nondegenerate K) (ht : 0 < t) (a : Three) :
    star (K.spatial t a) = K.spatial t (-a) := by
  have hp : point (-a).ofLp = -point a.ofLp := by
    change point (-a.ofLp) = _
    rw [eq_neg_iff_add_eq_zero,← point_add,neg_add_cancel,point_zero]
  change star (K.move t (point a.ofLp)) = K.move t (point (-a).ofLp)
  rw [h.reflected ht,hp]

def Recovers (J : ℝ → Three → EndOp E) :=
  ∀ v, Tendsto (fun t => J t 0 v) (𝓝[>] 0) (𝓝 v)

omit [CompleteSpace E] in
theorem Matches.recovery_iff (m : Matches J K) : Nondegenerate K ↔ Recovers J := by
  have he (v : E) : (fun s => K.act (tick s) v) =ᶠ[𝓝[>] (0:ℝ)] fun s => J s 0 v := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [← m t ht,Flow.spatial,locate_zero,add_zero]
  constructor
  · exact fun h v => (h.tick v).congr' (he v)
  intro h
  exact top_unique fun v _ => (h v).congr' (he v).symm

theorem Matches.necessary (m : Matches J K) (h : Nondegenerate K) :
    Equations J ∧ Difference J := by
  have he : Equations J := {
    join := by
      intro s t hs ht a b
      rw [← m _ (add_pos hs ht),← m s hs,← m t ht,K.spatial_join hs ht]
    reflect := by
      intro t ht a
      rw [← m t ht,← m t ht,h.spatial_star ht]
    bound := fun t ht a => by rw [← m t ht]; exact K.spatial_norm ht a
    recover := m.recovery_iff.mp h }
  exact ⟨he,m.difference he⟩

theorem extension_iff (J : ℝ → Three → EndOp E) :
    (Equations J ∧ Difference J) ↔ ∃ K, Nondegenerate K ∧ Matches J K := by
  refine ⟨fun ⟨h,d⟩ => ?_,fun ⟨_,hn,hm⟩ => hm.necessary hn⟩
  have hm := (h.represents d).matches
  exact ⟨_,hm.nondegenerate h,hm⟩

theorem calculus_iff (J : ℝ → Three → EndOp E) :
    (Equations J ∧ Difference J) ↔ Recovers J ∧ ∃ ρ, Represents J ρ := by
  refine ⟨fun ⟨h,d⟩ => ⟨h.recover,_,h.represents d⟩,?_⟩
  rintro ⟨hr,ρ,h⟩
  exact h.matches.necessary (h.matches.recovery_iff.mpr hr)

theorem euclidean_iff (J : ℝ → Three → EndOp E) :
    (Equations J ∧ Difference J) ↔ ∃ (R : Rep E) (hr : Forward R), Matches J hr.flow := by
  rw [extension_iff]
  constructor
  · rintro ⟨K,hn,hm⟩
    refine ⟨hn.rep,hn.forward,fun t ht a => ?_⟩
    exact (hn.eq_flow (spatial_future ht a)).symm.trans (hm t ht a)
  rintro ⟨R,hr,hm⟩
  exact ⟨_,(nondegenerate_iff _).mpr ⟨R,hr.realizes⟩,hm⟩

end ChargeLimit.Heat
