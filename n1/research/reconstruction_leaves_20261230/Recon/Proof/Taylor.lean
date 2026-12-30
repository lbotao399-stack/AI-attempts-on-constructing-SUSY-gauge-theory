import Recon.Stmt.Free
import Recon.Proof.OpeStable

/-!
# The node `Taylor`: the orders of the Taylor series above `N` give weights above `2N + 4`

A letter has weight at least `3`, and the order `k` adds `2k`. In a product of letters one replaces the Taylor polynomials one after the other.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

theorem ope_diff {N n : ℕ} (h : N ≤ n) (u) {A V : Alg} (hA : A ∈ Wd Set.univ) (hV : V ∈ Wd Set.univ) :
    ope n u A V - ope N u A V ∈ Wd (Set.Ioi (2 * N + 4)) := by
  refine wd_le (P := (Wd _).comap ((ope n u).flip V - (ope N u).flip V)) (fun L hL w => ?_) hA
  clear w
  change ope n u (word L) V - ope N u (word L) V ∈ Wd (Set.Ioi (2 * N + 4))
  induction L generalizing V with
  | nil => rw [word_nil, ope_one, ope_one, sub_self]; exact zero_mem _
  | cons l L ih =>
    have hL' : ∀ l ∈ L, l.Good := fun l hl => hL l (by simp [hl])
    obtain ⟨K, σ, Y, hK, hY, hd, e⟩ := step_letter u (hL l (by simp))
    obtain ⟨r, hr⟩ := sg_word σ L
    have s : ope n u (word (l :: L)) V - ope N u (word (l :: L)) V = (Y n - Y N) * ope n u (word L) V +
        Y N * (ope n u (word L) V - ope N u (word L) V) +
        r • (ope n u (word L) (K V) - ope N u (word L) (K V)) := by
      rw [word_cons, e, e, hr]
      simp only [map_smul, LinearMap.smul_apply, smul_sub]; noncomm_ring
    rw [s]
    refine add_mem (add_mem (mul_mem (S' := Set.univ) ?_ (hd N n h) (ope_wd n u (word_mem hL' trivial) hV))
      (mul_mem (S := Set.univ) ?_ (hY N) (ih hV hL')))
      (Submodule.smul_mem _ _ (ih (hK V hV) hL'))
    · exact fun a ha b _ => Nat.lt_add_right b ha
    · exact fun a _ b hb => Nat.lt_add_left a hb

/-- **The node `Taylor`.** -/
theorem taylor : Taylor := fun N n h u A hA V hV => by
  rw [hi_eq]; exact Wd_mono Set.subset_union_right (ope_diff h u hA hV)

example : Taylor := taylor

end Recon.Free

#print axioms Recon.Free.taylor
