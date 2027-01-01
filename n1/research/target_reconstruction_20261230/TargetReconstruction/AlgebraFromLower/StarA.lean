import TargetReconstruction.AlgebraFromLower.Nodes

/-! Reflection of the box flux using only the quarter-angle laws. -/

namespace TargetReconstruction.LowerAlgebra.A_Star
open Complex MeasureTheory Filter Function Paper
open scoped Topology ComplexConjugate
open Cone.Words (mirror flipInj flip2 twice eqSlot)
open Cone.Turn.Frame (avoid box side atPoint_eq)
open Flux.Jump (ins pre move_ins swap_update)
open Current.StarFlows (mirror_cons reflect_face)
open LabelTurns (Reflects)
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {k : ℕ} {x : Fin k → Space} {J : Fin 4 → V}

theorem reflectG (R : Reflects o G) (hx : Injective x) (u : Fin k → V) :
    conj (G k x u) = G k (mirror flip x) (mirror o.star u) := R k x u hx

/-- Split the left neighbour into its even and odd parts. -/
private theorem exchange (E : QuarterAngles o G) (hx : Injective x) (i j : Fin k)
    (h : i.val + 1 = j.val) (u : Fin k → V) (hj : o.par (u j) = -u j) :
    G k (x ∘ Equiv.swap i j) (u ∘ Equiv.swap i j) = G k x (update u i (o.par (u i))) := by
  have ne : j ≠ i := by omega
  have a := E.even k i j h (update u i (u i + o.par (u i))) x hx (by simp [twice, add_comm])
  have b := E.odd k i j h (update u i (u i - o.par (u i))) x hx
    (by simp [twice]) (by simpa [ne] using hj)
  have e : update (u ∘ Equiv.swap i j) j (u i) = u ∘ Equiv.swap i j := by simp
  simp only [swap_update, MultilinearMap.map_update_add, MultilinearMap.map_update_sub,
    update_eq_self, e] at a b
  linear_combination (a + b) / 2

/-- Moving the current to the head applies parity to all earlier labels. -/
private theorem moveOdd (E : QuarterAngles o G) {v : V} (hv : o.par v = -v)
    (p : Space) (j : Fin (k+1)) (u : Fin k → V) (hx : Injective (ins j p x)) :
    G _ (ins j p x) (ins j v u) = G _ (Fin.cons p x) (Fin.cons v (pre o j u)) := by
  induction j using Fin.induction generalizing u with
  | zero => simp [ins, show pre o 0 u = u by ext; simp [pre]]
  | succ i ih =>
    let w := update u i (o.par (u i))
    have h := exchange E hx i.castSucc i.succ rfl (ins i.succ v w) (by simp [ins, hv])
    have e : update (ins i.succ v w) i.castSucc (o.par (ins i.succ v w i.castSucc)) =
        ins i.succ v u := by
      rw [show ins i.succ v w i.castSucc = o.par (u i) by simp [ins, w], twice]
      simpa only [w, Fin.succAbove_succ_self, update_idem, update_eq_self] using
        (Fin.insertNth_update (α := fun _ => V) i.succ v i (u i) w).symm
    have hp : pre o i.castSucc w = pre o i.succ u := by
      funext n
      by_cases hn : n = i
      · simp [hn, pre, w]
      have hn' := Fin.val_ne_of_ne hn
      simp only [pre, w, update_of_ne hn, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    rw [move_ins, move_ins, e] at h
    rw [← h, ih w (by rw [← move_ins]; exact hx.comp (Equiv.swap _ _).injective), hp]

/-- The parity on the other labels contributes one minus sign. -/
private theorem reflectInsert (E : QuarterAngles o G) (R : Reflects o G)
    {v : V} (hv : o.par v = -v) (hx : Injective x) (u : Fin k → V)
    {p : Space} (hp : p ∉ Set.range x) :
    G _ (Fin.cons p x) (Fin.cons (o.star v) u) =
      -conj (G _ (Fin.cons (flip p) (mirror flip x)) (Fin.cons v (mirror o.star u))) := by
  have hi := Fin.cons_injective_of_injective hp hx
  have hm := flipInj hi
  have h := reflectG R hi (Fin.cons (o.star v) u)
  rw [mirror_cons] at hm
  rw [mirror_cons, mirror_cons] at h
  have hs := eqSlot (E.star_star v) hm (Fin.last k) (ins (Fin.last k) v (mirror o.star u))
  simp only [ins, Fin.update_insertNth] at hs
  have hf : Injective (Fin.cons (flip p) (mirror flip x)) := by
    refine Fin.cons_injective_of_injective ?_ (flipInj hx)
    rintro ⟨n, hn⟩
    exact hp ⟨n.rev, (show LeftInverse flip flip from flip2).injective hn⟩
  let w := mirror o.star u
  have ep : pre o (Fin.last k) w = o.par ∘ w := by
    funext n
    simp [pre, n.isLt]
  have par := LabelTurns.Laws.parG' E hf (Fin.cons v w)
  have eq : o.par ∘ (Fin.cons v w : Fin (k+1) → V) =
      update (Fin.cons v (o.par ∘ w)) 0 (-v) := by
    funext n
    cases n using Fin.cases <;> simp [hv]
  rw [eq, MultilinearMap.map_update_neg, Fin.update_cons_zero] at par
  rw [hs, moveOdd E hv _ _ _ hm, ep, neg_eq_iff_eq_neg.mp par] at h
  simpa using congrArg (conj : ℂ → ℂ) h

/-- Reflection exchanges the time faces and conjugates the spatial weights. -/
theorem reflectFlux (E : QuarterAngles o G) (R : Reflects o G)
    (hj : ∀ μ, o.par (J μ) = -J μ) (hx : Injective x) (u : Fin k → V) (c : Space) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, conj (boxFlux G J (flip c) r (mirror flip x) (mirror o.star u)) =
      boxFlux G (fun μ => o.star (J μ)) c r x u := by
  filter_upwards [avoid x c, self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  rw [box, box, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨T, hT, ha⟩ := reflect_face i r
  rw [← integral_conj, ← hT]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  let U := side G J (mirror flip x) (mirror o.star u) (flip c) i
  let W := side G (fun μ => o.star (J μ)) x u c i
  have e (t : ℝ) (ht : |t| = r) :
      conj (U (if i = 3 then -t else t) (T p)) = if i = 3 then -W t p else W t p := by
    unfold U W side
    rw [← ha, atPoint_eq, atPoint_eq, reflectInsert E R (hj i) hx u (hr i t ht p)]
    by_cases hi : i = 3 <;> simp [Cone.Turn.wt, hi]
  have ep := e r (abs_of_pos hr')
  have em := e (-r) (by rw [abs_neg, abs_of_pos hr'])
  change conj (U r (T p) - U (-r) (T p)) = W r p - W (-r) p
  rw [map_sub]
  by_cases hi : i = 3
  · simp only [hi, if_true, neg_neg] at ep em
    rw [em, ep]
    ring
  · simp only [hi, if_false] at ep em
    rw [ep, em]

end
end TargetReconstruction.LowerAlgebra.A_Star
