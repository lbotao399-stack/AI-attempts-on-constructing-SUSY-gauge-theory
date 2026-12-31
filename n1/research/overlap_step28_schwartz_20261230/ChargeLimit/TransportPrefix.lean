import ChargeLimit.TransportPath
import ChargeLimit.TransportLeak

/-! Prefix correction at a level and final reading at the cutoff. The construction is linear in the original insertion. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

open Finset

namespace Tower

variable (T)

def charge (N s i : ℕ) : E N →ₗ[ℂ] Read :=
  (up (T.M N) i s).comp (T.z N i)

def r (N s : ℕ) : E N →ₗ[ℂ] Read :=
  ∑ i ∈ range s, T.charge N s i

def w (N : ℕ) : E N →ₗ[ℂ] Read :=
  T.read N + T.r N N

theorem formula (N : ℕ) (x : E N) :
    T.w N x = T.read N x + ∑ i ∈ range N, up (T.M N) i N (T.z N i x) := by
  simp only [w,LinearMap.add_apply,r,LinearMap.sum_apply,charge,LinearMap.comp_apply]

lemma r_step (N s : ℕ) (x : E N) :
    T.r N (s+1) x = back (T.M N s) (T.r N s x + T.z N s x) := by
  simp only [r,LinearMap.sum_apply,charge,LinearMap.comp_apply]
  rw [sum_range_succ,map_add,map_sum,up_step _ le_rfl,up_self,LinearMap.id_apply]
  congr 1
  exact sum_congr rfl fun i hi => up_step _ (mem_range.mp hi).le _

end Tower

theorem Estimates.corrected (e : Estimates T p N) (hs : s < N) (x : E N) :
    T.M N s (T.coord N (s+1) x + T.r N (s+1) x) = T.coord N s x + T.r N s x := by
  rw [T.r_step,map_add,e.redo hs,e.coord hs]
  abel

end ChargeLimit.Transport
