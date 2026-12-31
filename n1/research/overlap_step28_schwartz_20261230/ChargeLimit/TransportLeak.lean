import ChargeLimit.TransportPush

/-! Exact evolution of the low coordinates and the array in the kernel. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

namespace Estimates

lemma kernel (e : Estimates T p N) (hs : s ≤ N) (x : E N) :
    T.read s (T.Q N s x) = 0 := by
  rw [Tower.Q,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,(e.sections hs).right]
  exact sub_self _

lemma push (e : Estimates T p N) (hs : s < N) (x : E N) :
    T.push N s x = T.lift N s (T.M N s (T.coord N (s+1) x)) +
      T.step s (T.Q N (s+1) x) := by
  rw [T.push_step hs,T.split N (s+1),map_add,e.transport hs]

theorem coord (e : Estimates T p N) (hs : s < N) (x : E N) :
    T.coord N s x = T.M N s (T.coord N (s+1) x) + T.z N s x := by
  change T.read s (T.push N s x) = _
  rw [e.push hs,map_add,(e.sections hs.le).right]
  rfl

theorem remainder (e : Estimates T p N) (hs : s < N) (x : E N) :
    T.Q N s x = T.step s (T.Q N (s+1) x) - T.lift N s (T.z N s x) := by
  rw [Tower.Q,LinearMap.sub_apply,LinearMap.comp_apply,e.push hs,e.coord hs,map_add]
  abel

end Estimates

end ChargeLimit.Transport
