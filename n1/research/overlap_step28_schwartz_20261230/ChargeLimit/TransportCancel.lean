import ChargeLimit.TransportPrefix

/-! Subtracting the fitted bare stencil removes all propagated low coordinates, simultaneously on every level. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

theorem Estimates.aligned (e : Estimates T p N) (hs : s ≤ N) (x : E N) :
    T.push N s (T.raw N (T.w N x)) = T.lift N s (T.coord N s x + T.r N s x) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    rw [T.push_top,T.lift_top,T.coord_top]
    rfl
  | of_succ j hj ih =>
    rw [T.push_step hj,ih,e.transport hj,e.corrected hj]

def Tower.remove (T : Tower E) (N : ℕ) : E N →ₗ[ℂ] E N :=
  LinearMap.id - (T.raw N).comp (T.w N)

theorem Estimates.cancel (e : Estimates T p N) (hs : s ≤ N) (x : E N) :
    T.push N s (T.remove N x) = T.Q N s x - T.lift N s (T.r N s x) := by
  rw [Tower.remove,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    map_sub,e.aligned hs,T.split N s x,map_add]
  abel

lemma down_first (M : ℕ → Slow) (hs : s < N) (x : Read) :
    down M s N x = M s (down M (s+1) N x) := by
  change s+1 ≤ N at hs
  induction N, hs using Nat.le_induction generalizing x with
  | base => rw [down_step _ le_rfl,down_self,down_self]; rfl
  | succ n h ih =>
    rw [down_step _ (by omega : s ≤ n),down_step _ h,ih]

theorem Estimates.decompose (e : Estimates T p N) (hs : s ≤ N) (x : E N) :
    T.push N s x =
      T.lift N s (down (T.M N) s N (T.w N x) - T.r N s x) + T.Q N s x := by
  have he : down (T.M N) s N (T.w N x) = T.coord N s x + T.r N s x := by
    induction hs using Nat.decreasingInduction with
    | self => rw [down_self,T.coord_top]; rfl
    | of_succ j hj ih => rw [down_first _ hj,ih,e.corrected hj]
  rw [he,add_sub_cancel_right]
  exact T.split _ _ _

end ChargeLimit.Transport
