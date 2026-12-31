import TargetReconstruction.Current.Nodes
import TargetReconstruction.Cone.VarFlux

/-!
# The Ward identity of the second variation around the box
-/

namespace TargetReconstruction.Current
open Complex MeasureTheory Filter Paper Function Cone Cone.Words
open scoped Topology
noncomputable section
namespace Twice
open Flux (hit)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {D D' : Module.End ℂ V} {J : Fin 4 → V}

/-- The Ward identity for lists gives the indexed sum for any injective configuration. -/
theorem ward (W : ∀ w, Apart w → wardSum o G D' w = 0)
    (hx : Injective x) (u : Fin k → V) : total o G D' x u = 0 := by
  rw [← wardPack]
  apply W
  simpa only [Apart, places, pack, List.map_ofFn, comp_def, List.nodup_ofFn] using hx

/-- An odd label in the first slot contributes a minus sign under parity. -/
theorem oddFirst {v : V} (h : IsNull G (o.par v + v)) {p : Space}
    (hi : Injective (Fin.cons p x)) (u : Fin k → V) :
    G (k+1) (Fin.cons p x) (Fin.cons (o.par v) u) =
      -G (k+1) (Fin.cons p x) (Fin.cons v u) := by
  have e := h _ 0 (Fin.cons v u) _ hi
  rwa [MultilinearMap.map_update_add, Fin.update_cons_zero, Fin.update_cons_zero,
    add_eq_zero_iff_eq_neg] at e

/-- Applying Ward with the current first transfers its variation to the other slots. -/
theorem insertWard (W : ∀ w, Apart w → wardSum o G D' w = 0)
    {v : V} (h : IsNull G (o.par v + v)) {p : Space}
    (hi : Injective (Fin.cons p x)) (u : Fin k → V) :
    G (k+1) (Fin.cons p x) (Fin.cons (D' v) u) =
      ∑ n, G (k+1) (Fin.cons p x) (Fin.cons v (hit o D' n u)) := by
  have first : hit o D' 0 (Fin.cons v u) = Fin.cons (D' v) u := by
    funext m
    cases m using Fin.cases <;> simp [hit]
  have later (n : Fin k) : hit o D' n.succ (Fin.cons v u) =
      Fin.cons (o.par v) (hit o D' n u) := by
    funext m
    cases m using Fin.cases <;> simp [hit]
  have e := ward W hi (Fin.cons v u)
  rwa [total, Fin.sum_univ_succ, first, show
      (∑ n : Fin k, G (k+1) (Fin.cons p x) (hit o D' n.succ (Fin.cons v u))) =
      -(∑ n, G (k+1) (Fin.cons p x) (Fin.cons v (hit o D' n u))) by
        simp only [later, oddFirst h hi, Finset.sum_neg_distrib],
    ← sub_eq_add_neg, sub_eq_zero] at e

/-- When the earlier slot is odd, interchanging two distinct hits reverses the sign. -/
theorem swapHits (h : ∀ v, IsNull G (o.par (D v) + D (o.par v)))
    (hx : Injective x) (u : Fin k → V) {i j : Fin k} (hij : i < j) :
    G k x (hit o D i (hit o D' j u)) + G k x (hit o D' j (hit o D i u)) = 0 := by
  let w := hit o D i (hit o D' j u)
  have e : update w i (o.par (D (u i))) = hit o D' j (hit o D i u) := by
    funext n
    by_cases hn : n = i
    · simp [hn, hit, hij]
    rw [update_of_ne hn]
    by_cases hn' : n = j
    · simp [w, hit, hn', hij.ne', not_lt.mpr hij.le]
    simp only [w, hit, hn, hn', if_false]
    by_cases a : n < i <;> by_cases b : n < j <;> simp [a,b]
  have f : update w i (D (o.par (u i))) = w := by
    have hw : w i = D (o.par (u i)) := by simp [w, hit, hij]
    rw [← hw, update_eq_self]
  have z := h (u i) k i w x hx
  rwa [MultilinearMap.map_update_add, e, f, add_comm] at z

/-- Two hits at the same slot cancel every parity factor before it. -/
theorem sameHit (o : Ops V) (D D' : Module.End ℂ V) (u : Fin k → V) (i : Fin k) :
    hit o D i (hit o D' i u) = update u i (D (D' (u i))) := by
  funext n
  by_cases hn : n = i
  · simp [hn, hit]
  by_cases h : n < i <;> simp [hit, hn, h, twice]

/-- Adding Ward for the varied word cancels all terms except the two hits at the center. -/
theorem sumHits (W : ∀ w, Apart w → wardSum o G D' w = 0)
    (h : ∀ v, IsNull G (o.par (D v) + D (o.par v)))
    (h' : ∀ v, IsNull G (o.par (D' v) + D' (o.par v)))
    (hx : Injective x) (u : Fin k → V) (i : Fin k) :
    (∑ n, G k x (hit o D i (hit o D' n u))) =
      G k x (update u i (D (D' (u i)) + D' (D (u i)))) := by
  rw [← add_zero (∑ n, _), ← ward W hx (hit o D i u), total, ← Finset.sum_add_distrib,
    Finset.sum_eq_single i]
  · rw [sameHit, sameHit, MultilinearMap.map_update_add]
  · intro n _ hn
    rcases hn.lt_or_gt with hn | hn
    · rw [add_comm]
      exact swapHits h' hx u hn
    exact swapHits h hx u hn
  · simp

end Twice
end
end TargetReconstruction.Current
