import ChargeLimit.EdgeLimit

/-! The real limits are a strongly continuous group of unitary
operators. The original holomorphic flow therefore has the
spectrum of this group, with the same simultaneous fixed space. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}

namespace Nondegenerate
variable (h : Nondegenerate K)
include h

theorem zero (v : E) : h.edge 0 v = v :=
  tendsto_nhds_unique (h.limit 0 v) (by simpa only [Flow.move_zero] using h.tick v)

theorem plus (x : X) (v w : E) : h.edge x (v+w) = h.edge x v + h.edge x w := by
  apply tendsto_nhds_unique (h.limit x _)
  simp_rw [map_add]
  exact (h.limit x v).add (h.limit x w)

theorem scale (x : X) (c : ℂ) (v : E) : h.edge x (c • v) = c • h.edge x v := by
  apply tendsto_nhds_unique (h.limit x _)
  simp_rw [map_smul]
  exact (h.limit x v).const_smul c

theorem product (hs : 0 < s) (x y : X) (v : E) :
    K.move s x (h.edge y v) = K.move s (x+y) v := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (((K.move s x).continuous.tendsto _).comp (h.limit y v))
    (((K.move s (x+y)).continuous.tendsto _).comp (h.tick v)) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change (K.move s x * K.move t y) v = (K.move s (x+y) * K.act (Heat.tick t)) v
  rw [← K.move_zero t,K.move_mul hs ht,K.move_mul hs ht,add_zero]

theorem add (x y : X) (v : E) : h.edge (x+y) v = h.edge x (h.edge y v) := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.limit _ _) (h.limit _ _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact (h.product ht x y v).symm

theorem contraction (x : X) (v : E) : ‖h.edge x v‖ ≤ ‖v‖ :=
  le_of_tendsto (h.limit x v).norm
    (eventually_mem_nhdsWithin.mono fun _ ht => contract_vec (K.move_norm ht x) v)

def unitary (h : Nondegenerate K) (x : X) : E ≃ₗᵢ[ℂ] E where
  toFun := h.edge x
  invFun := h.edge (-x)
  left_inv v := by rw [← h.add,neg_add_cancel,h.zero]
  right_inv v := by rw [← h.add,add_neg_cancel,h.zero]
  map_add' := h.plus x
  map_smul' := h.scale x
  norm_map' v := by
    refine (h.contraction x v).antisymm ?_
    simpa only [← h.add,neg_add_cancel,h.zero] using h.contraction (-x) (h.edge x v)

def rep (h : Nondegenerate K) : Rep E where
  U := h.unitary
  zero := h.zero
  add := h.add
  cont := h.continuous

theorem realizes : Realizes h.rep K := h.limit

theorem forward : Forward h.rep := h.realizes.forward

theorem eq_flow {z : Four} (hz : z ∈ future) : K.act z = h.forward.flow.act z :=
  h.realizes.unique h.forward.realizes hz

theorem fixed : K.fixed = h.rep.fixedSpace := by
  rw [← h.forward.fixed_space]
  ext x
  rw [Flow.fixed_iff,Flow.fixed_iff,h.eq_flow (tick_future one_pos)]

theorem reflected (ht : 0 < t) (x : X) :
    star (K.move t x) = K.move t (-x) := by
  rw [Flow.move,Flow.move,h.eq_flow (front_mem ht x),h.eq_flow (front_mem ht (-x))]
  exact h.forward.reflected ht x

end Nondegenerate

theorem nondegenerate_iff (K : Flow E) : Nondegenerate K ↔ ∃ R, Realizes R K := by
  refine ⟨fun h => ⟨_,h.realizes⟩,fun ⟨R,h⟩ => ?_⟩
  exact top_unique fun v _ => h.recovery v

end ChargeLimit.Heat
