import Recon.Stmt.Fixed

/-! # The node `ReverseOrder`: fields at spacelike distance in the reversed order

Reversing a product of operators that commute up to signs gives a sign that depends on these signs only. -/

noncomputable section

open GoT GoT.Theory LatticeGap LatticeDag

namespace Recon.Rev

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- An operator moves past a product. -/
theorem past (x : R) : ∀ {n : ℕ} (f : Fin n → R) (d : Fin n → ℂ), (∀ j, x * f j = d j • (f j * x)) →
    x * (List.ofFn f).prod = (∏ j, d j) • ((List.ofFn f).prod * x)
  | 0, _, _, _ => by simp
  | n + 1, f, d, h => by
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, h 0, smul_mul_assoc, mul_assoc, past x _ _ fun j => h j.succ, mul_smul_comm, smul_smul,
      Fin.prod_univ_succ, mul_assoc]

theorem reverse : ∀ (n : ℕ) (c : Fin n → Fin n → ℂ), (∀ i j, c i j ^ 2 = 1) → ∃ a : ℂ, a ^ 2 = 1 ∧
    ∀ (R : Type) [Ring R] [Algebra ℂ R] (f : Fin n → R),
    (∀ i j, i < j → f i * f j = c i j • (f j * f i)) → (List.ofFn f).prod = a • (List.ofFn (f ∘ Fin.rev)).prod
  | 0, _, _ => ⟨1, by simp, fun R _ _ f _ => by simp⟩
  | n + 1, c, hc => by
    obtain ⟨a, ha, h⟩ := reverse n (fun i j => c i.succ j.succ) fun i j => hc _ _
    refine ⟨a * ∏ j : Fin n, c 0 j.rev.succ, ?_, fun R _ _ f hf => ?_⟩
    · rw [mul_pow, ha, one_mul, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun j _ => hc _ _
    · have e : (List.ofFn (f ∘ Fin.rev)).prod = (List.ofFn ((fun j : Fin n => f j.succ) ∘ Fin.rev)).prod * f 0 := by
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        simp only [Function.comp_apply, Fin.rev_last, Fin.rev_castSucc]
        rfl
      rw [e, List.ofFn_succ, List.prod_cons, h R (fun j => f j.succ) fun i j ij => hf _ _ (Fin.succ_lt_succ_iff.2 ij), mul_smul_comm,
        past (f 0) ((fun j : Fin n => f j.succ) ∘ Fin.rev) (fun j => c 0 j.rev.succ) fun j => hf _ _ (Fin.succ_pos _), smul_smul]

theorem spacelike_symm {f g : Test} (h : Spacelike f g) : Spacelike g f := fun x hx y hy => by
  have := h y hy x hx
  have e : spaceSq (x - y) = spaceSq (y - x) := by simp only [spaceSq, PiLp.sub_apply]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]; linarith [show (x 0 - y 0) ^ 2 = (y 0 - x 0) ^ 2 by ring]

end Recon.Rev

namespace Recon.Fixed
open Classical in
/-- **The node `ReverseOrder`.** -/
theorem reverseOrder : ReverseOrder := by
  intro n s hs
  obtain ⟨a, a2, ha⟩ := Rev.reverse n (fun i j => if s i = -1 ∧ s j = -1 then -1 else 1) fun i j => by dsimp only; split_ifs <;> norm_num
  refine ⟨a, a2, fun T hl V h hV hsp => ?_⟩
  have key := ha (Module.End ℂ T.U.smooth) (fun j => T.field (V j) (h j)) fun i j ij => by
    dsimp only
    have even (k) (e : s k = 1) : T.par (V k) = V k := by rw [hV, e, one_smul]
    have odd (k) (e : s k = -1) : T.par (V k) = -V k := by rw [hV, e, neg_one_smul]
    split_ifs with c
    · rw [neg_one_smul]; exact hl.local_odd _ _ (odd i c.1) (odd j c.2) _ _ (hsp i j ij)
    · rw [one_smul]
      rcases hs i with e | e
      · exact hl.local_even _ _ (even i e) _ _ (hsp i j ij)
      · exact (hl.local_even _ _ (even j ((hs j).resolve_right fun e' => c ⟨e, e'⟩)) _ _ (Rev.spacelike_symm (hsp i j ij))).symm
  exact congrArg (fun F : Module.End ℂ T.U.smooth => F T.Ω) key

example : ReverseOrder := reverseOrder

end Recon.Fixed
