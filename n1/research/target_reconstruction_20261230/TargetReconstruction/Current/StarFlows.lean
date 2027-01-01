import TargetReconstruction.Current.Nodes
import TargetReconstruction.Cone.Var
import TargetReconstruction.Cone.Turn
import TargetReconstruction.FluxInputs.JumpStats

/-!
# The flux of the adjoint current is the adjoint variation
-/

namespace TargetReconstruction.Current
open Complex MeasureTheory Filter Paper Function Cone Words
open scoped Topology ComplexConjugate
noncomputable section

namespace StarFlows
open Flux (hit)
open Flux.Jump (ins pre move_ins)
open Turn Turn.Frame

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {k : ℕ} {x : Fin k → Space} {d : Fin 4 → Module.End ℂ V}
  {J : Fin 4 → V} {D : Module.End ℂ V}

/-- Each field passed by an odd insertion acquires a parity factor. -/
theorem move (E : RightAngles o G) {v : V} (hv : o.par v = -v) (p : Space)
    (j : Fin (k+1)) (u : Fin k → V) (hx : Injective (ins j p x)) :
    G _ (ins j p x) (ins j v u) = G _ (Fin.cons p x) (Fin.cons v (pre o j u)) := by
  induction j using Fin.induction generalizing u with
  | zero => simp [ins, show pre o 0 u = u by ext; simp [pre]]
  | succ i ih =>
    let w := update u i (o.par (u i))
    have hi : Injective (ins i.castSucc p x) := by
      rw [← move_ins]
      exact hx.comp (Equiv.swap _ _).injective
    have h := cross E hi (j := i.succ) (i := i.castSucc) rfl (ins i.castSucc v w) true
      (by simp [Words.grade, ins, hv])
    have e : update (ins i.castSucc v w) i.succ
        (twist o true (ins i.castSucc v w i.succ)) = ins i.castSucc v u := by
      have a : ins i.castSucc v w i.succ = o.par (u i) := by simp [ins, w]
      rw [a, show twist o true (o.par (u i)) = u i from twice o _]
      simpa only [w, Fin.succAbove_castSucc_self, update_idem, update_eq_self] using
        (Fin.insertNth_update (α := fun _ => V) i.castSucc v i (u i) w).symm
    have sw {A : Type} (a : A) (b : Fin k → A) :
        ins i.castSucc a b ∘ Equiv.swap i.castSucc i.succ = ins i.succ a b := by
      rw [← move_ins]
      funext n
      simp
    have hp : pre o i.castSucc w = pre o i.succ u := by
      funext n
      by_cases hn : n = i
      · simp [hn, pre, w]
      have hn' := Fin.val_ne_of_ne hn
      simp only [pre, w, update_of_ne hn, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    rw [e, sw, sw, ih w hi, hp] at h
    exact h.symm

/-- Reversing a word places its initial insertion at the last index. -/
theorem mirror_cons {A B : Type} (f : A → B) (a : A) (u : Fin k → A) :
    mirror f (Fin.cons a u) = ins (Fin.last k) (f a) (mirror f u) := by
  funext n
  cases n using Fin.lastCases <;> simp [mirror, ins, Fin.rev_castSucc]

/-- The reflected current moves to the front with one overall minus sign. -/
theorem reflect_insert (E : RightAngles o G) {v : V} (hv : o.par v = -v)
    (hx : Injective x) (u : Fin k → V) {p : Space} (hp : p ∉ Set.range x) :
    G _ (Fin.cons p x) (Fin.cons (o.star v) u) =
      -conj (G _ (Fin.cons (flip p) (mirror flip x)) (Fin.cons v (mirror o.star u))) := by
  have hi := Fin.cons_injective_of_injective hp hx
  have hm := flipInj hi
  have h := realG E hi (Fin.cons (o.star v) u)
  rw [mirror_cons] at hm
  rw [mirror_cons, mirror_cons] at h
  have hs := eqSlot (E.star_star v) hm (Fin.last k)
    (ins (Fin.last k) v (mirror o.star u))
  simp only [ins, Fin.update_insertNth] at hs
  have hf : Injective (Fin.cons (flip p) (mirror flip x)) := by
    refine Fin.cons_injective_of_injective ?_ (flipInj hx)
    rintro ⟨n, hn⟩
    exact hp ⟨n.rev, (show LeftInverse flip flip from flip2).injective hn⟩
  have ep : pre o (Fin.last k) (mirror o.star u) = o.par ∘ mirror o.star u := by
    funext n
    simp [pre, n.isLt]
  rw [hs, move E hv _ _ _ hm, ep, Variation.parInsert E v hv hf] at h
  simpa using congrArg (conj : ℂ → ℂ) h.symm

/-- Time reflection preserves the face measure and reverses only the time normal. -/
theorem reflect_face (i : Fin 4) (r : ℝ) : ∃ T : Face → Face,
    (∀ g : Face → ℂ, (∫ u in cube r, g (T u)) = ∫ u in cube r, g u) ∧
    ∀ (c : Space) (t : ℝ) (u : Face), flip (c + face i t u) =
      flip c + face i (if i = 3 then -t else t) (T u) := by
  let T := fun (u : Face) (a : Fin 3) => if i.succAbove a = 3 then -u a else u a
  have hm : MeasurePreserving T := by
    have hs (a : Fin 3) : MeasurePreserving
        (fun t : ℝ => if i.succAbove a = 3 then -t else t) := by
      by_cases h : i.succAbove a = 3
      · simp only [h, if_true]
        exact Measure.measurePreserving_neg _
      · simp only [h, if_false]
        exact MeasurePreserving.id _
    exact volume_preserving_pi (α' := fun _ => ℝ) (β' := fun _ => ℝ) hs
  have ht : Involutive T := by
    intro u
    funext a
    simp only [T]
    split <;> simp
  have eq : T ⁻¹' cube r = cube r := by
    have mem (u : Face) : u ∈ cube r ↔ ∀ a, |u a| ≤ r := by
      simp [cube, Pi.le_def, abs_le, forall_and]
    ext u
    rw [Set.mem_preimage, mem, mem]
    simp [T, apply_ite abs]
  refine ⟨T, fun g => ?_, fun c t u => ?_⟩
  · have h := hm.restrict_preimage (s := cube r) measurableSet_Icc
    rw [eq] at h
    exact h.integral_comp (hm.measurable.measurableEmbedding ht.injective) g
  · ext j
    refine Fin.succAboveCases i ?_ (fun a => ?_) j
    · simp only [flip_coord, PiLp.add_apply, face, Fin.insertNth_apply_same]
      split <;> simp [add_comm]
    · simp only [flip_coord, PiLp.add_apply, face, Fin.insertNth_apply_succAbove, T]
      split <;> simp [add_comm]

/-- The sign from the odd insertion cancels the sign from the normals and weights. -/
theorem reflect_flux (E : RightAngles o G) (hj : ∀ μ, o.par (J μ) = -J μ)
    (hx : Injective x) (u : Fin k → V) (c : Space) :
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
      conj (U (if i = 3 then -t else t) (T p)) =
        if i = 3 then -W t p else W t p := by
    unfold U W side
    rw [← ha, atPoint_eq, atPoint_eq, reflect_insert E (hj i) hx u (hr i t ht p)]
    by_cases hi : i = 3 <;> simp [wt, hi]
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

/-- Reversal exchanges the parity prefix with the suffix in a single Ward term. -/
theorem reflect_hit (E : RightAngles o G) (L : VarLaws o G d D) (hx : Injective x)
    (u : Fin k → V) (i : Fin k) :
    G k x (hit o (o.adjointVariation D) i u) =
      conj (G k (mirror flip x) (hit o D i.rev (mirror o.star u))) := by
  rw [← realG E (flipInj hx), ← parG E hx]
  have e : mirror flip (mirror flip x) = x := by ext n; simp [mirror]
  rw [e]
  apply eqG hx
  intro n
  simp only [comp_apply, mirror, Fin.rev_rev, hit, Fin.rev_lt_rev, Fin.rev_inj]
  rcases lt_trichotomy n i with h|rfl|h
  · simp only [h, not_lt.mpr h.le, h.ne, if_true, if_false, twice]
    exact Same.symm (E.star_star _)
  · simp only [lt_self_iff_false, if_false, if_true]
    exact adjHit E L _
  · simp only [h, not_lt.mpr h.le, h.ne', if_true, if_false]
    exact Same.symm (Same.trans (starPar E _) (Same.par (E.star_star _) E))

end StarFlows

/-- Reflecting the small-box limit identifies the flux of the adjoint current. -/
theorem starFlowsNode : StarFlowsNode := by
  intro V _ _ o G d J D E hd F k u x hx i
  have L := (varNode V o G d J D E hd F).1
  have h := F.flux k (mirror o.star u) (mirror flip x) (flipInj hx) i.rev
  rw [show mirror flip x i.rev = flip (x i) by simp [mirror]] at h
  change Tendsto _ _ (𝓝 (G k x (Flux.hit o (o.adjointVariation D) i u)))
  rw [StarFlows.reflect_hit E L hx u i]
  exact (continuous_star.continuousAt.tendsto.comp h).congr'
    (StarFlows.reflect_flux E F.odd hx u (x i))

end
end TargetReconstruction.Current
