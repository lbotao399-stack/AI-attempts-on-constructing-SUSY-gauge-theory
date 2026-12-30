import Recon.Proof.SortedAverage

/-!
# The node `Twelve`: the scalars without `μ̄` up to dimension six are `S` and `S²`

The fields that `red` fixes and that have dotted weight zero are words in `λ_c(μ_α)` with at most four letters, and undotted weight zero
asks for as many `μ₀` as `μ₁`. The average over the signed permutations sends each such word to a multiple of `S` or `S²`.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free.Tw

/-- The name of `λ_c(μ_α)`. -/
def nn (c : Fin 3) (α : Fin 2) : Name := (0, c, ![![1, 0], ![0, 1]] α, 0)
def a (c : Fin 3) : Alg := lam c (μ 0)
def b (c : Fin 3) : Alg := lam c (μ 1)

theorem nn0 (c) : (nn c 0).letter = a c := by change lam c _ = _; rw [a]; congr 1; simp [Name.poly, nn]
theorem nn1 (c) : (nn c 1).letter = b c := by change lam c _ = _; rw [b]; congr 1; simp [Name.poly, nn]
theorem nlw_nn (c α) : nlw (nn c α) = ![-1, 1] α := by fin_cases α <;> simp [nlw, nn]

/-! ## Words that `red` fixes -/

theorem red_letter (l : Name) : red l.letter = if (l.1 = 0 ∨ l.1 = 3) ∧ l.2.2.2 0 = 0 then l.letter else 0 := by
  have h : r0 l.poly = if l.2.2.2 0 = 0 then l.poly else 0 := by
    rw [Name.poly, map_mul, Fin.prod_univ_two, Fin.prod_univ_two]
    split_ifs with h
    · simp [h]
    · simp [h]
  obtain ⟨t, c, p⟩ := l
  fin_cases t
  · change red (lam c _) = if _ then lam c _ else 0; rw [red_lam, h]; simp only [apply_ite (lam c), lam_zero]; simp
  · change red (lamb c _) = _; rw [red_lamb]; simp
  · change red (Ff c _) = _; rw [red_Ff]; simp
  · change red (Fbar c _) = if _ then Fbar c _ else 0; rw [red_Fbar, h]; simp only [apply_ite (Fbar c), Fbar_zero]; simp

theorem red_word (L : List Name) : red (word L) = if ∀ l ∈ L, (l.1 = 0 ∨ l.1 = 3) ∧ l.2.2.2 0 = 0 then word L else 0 := by
  induction L with
  | nil => simp [word]
  | cons l L ih =>
    have e : word (l :: L) = l.letter * word L := by simp [word]
    rw [e, map_mul, ih, red_letter]
    simp only [List.forall_mem_cons]
    by_cases h : (l.1 = 0 ∨ l.1 = 3) ∧ l.2.2.2 0 = 0
    · by_cases h' : ∀ l ∈ L, (l.1 = 0 ∨ l.1 = 3) ∧ l.2.2.2 0 = 0
      · rw [if_pos h, if_pos h', if_pos ⟨h, h'⟩]
      · rw [if_pos h, if_neg h', mul_zero, if_neg fun k => h' k.2]
    · rw [if_neg h, zero_mul, if_neg fun k => h k.1]

theorem rws_zero {L : List Name} (h : ∀ l ∈ L, 0 ≤ nrw l) : 0 ≤ rws L ∧ (rws L = 0 → ∀ l ∈ L, nrw l = 0) := by
  induction L with
  | nil => simp [rws]
  | cons a L ih =>
    have e : rws (a :: L) = nrw a + rws L := by simp [rws]
    rw [List.forall_mem_cons] at h
    obtain ⟨i, j⟩ := ih h.2
    have := h.1
    refine ⟨by omega, fun k => List.forall_mem_cons.2 ⟨by omega, j (by omega)⟩⟩

theorem is_nn {l : Name} (g : l.Good) (h : (l.1 = 0 ∨ l.1 = 3) ∧ l.2.2.2 0 = 0) (r : nrw l = 0) : ∃ c α, l = nn c α := by
  obtain ⟨t, c, p, q⟩ := l
  obtain ⟨h, h0⟩ := h
  simp only at h h0
  simp only [nrw, h0] at r
  have h1 : q 1 = 0 := by omega
  have q0 : q = 0 := by funext i; fin_cases i <;> assumption
  simp only [Name.Good, Fin.sum_univ_two, h0, h1] at g
  rcases h with rfl | rfl
  · simp at g
    have : (p 0 = 1 ∧ p 1 = 0) ∨ (p 0 = 0 ∧ p 1 = 1) := by omega
    rcases this with ⟨u, v⟩ | ⟨u, v⟩
    · exact ⟨c, 0, by rw [nn, q0]; congr; funext i; fin_cases i <;> simpa⟩
    · exact ⟨c, 1, by rw [nn, q0]; congr; funext i; fin_cases i <;> simpa⟩
  · simp at g; omega

theorem len_le {L : List Name} (g : ∀ l ∈ L, l.Good) : 3 * L.length ≤ wt L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.forall_mem_cons] at g
    have := ih g.2; have := good_wt g.1
    simp only [wt, List.map_cons, List.sum_cons, List.length_cons] at *; omega

theorem words {x : Alg} (h : x ∈ Low 12) (hl : LW 0 x) (hr : RW 0 x) (e : red x = x) :
    x ∈ Submodule.span ℂ (word '' {L | L ≠ [] ∧ L.length ≤ 4 ∧ (∀ l ∈ L, ∃ c α, l = nn c α) ∧ lws L = 0}) := by
  refine fix_mem (T := red.toLinearMap) (select_rw (select_lw h.1 hl) hr) e ?_
  rintro L ⟨⟨⟨hn, hg, hw⟩, l0⟩, r0⟩
  rw [AlgHom.toLinearMap_apply, red_word]
  split_ifs with h
  · refine Submodule.subset_span ⟨L, ⟨hn, by have := len_le hg; omega, fun l hl => is_nn (hg l hl) (h l hl) ?_, l0⟩, rfl⟩
    exact (rws_zero fun l hl => by rw [nrw, (h l hl).2]; simp).2 r0 l hl
  · exact zero_mem _

/-! ## The average of these words -/

theorem anti (c d) : b c * a d = -(a d * b c) := od_od _ _
theorem self (w : Lett) : (od w * od w : Alg) = 0 := by
  have h := od_od (U := Lett) w w
  have : (2 : ℂ) • (od w * od w : Alg) = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

theorem sum_perm_two (G : Fin 3 → Fin 3 → Alg) (h : ∀ c, G c c = 0) {c d : Fin 3} (hn : c ≠ d) :
    ∑ p : Equiv.Perm (Fin 3), G (p c) (p d) = ∑ c, ∑ d, G c d := by
  rw [sum_perm]
  simp only [Fin.sum_univ_three, h]
  fin_cases c <;> fin_cases d <;> first | exact absurd rfl hn | (simp [Equiv.swap_apply_def]; abel)

theorem square : sS * sS = -∑ c, ∑ d, a c * (a d * (b c * b d)) := by
  have (c d : Fin 3) : a c * b c * (a d * b d) = -(a c * (a d * (b c * b d))) := by
    rw [mul_assoc, ← mul_assoc (b c), anti, neg_mul, mul_neg, mul_assoc]
  change (∑ c, a c * b c) * (∑ c, a c * b c) = _
  simp only [Finset.sum_mul_sum, this, Finset.sum_neg_distrib]

/-- The span of `S` and `S²`. -/
def M : Submodule ℂ Alg := Submodule.span ℂ {sS, sS * sS}
/-- The average. -/
def T : Alg →ₗ[ℂ] Alg := avP ∘ₗ avD

theorem four' {c d : Fin 3} (hn : c ≠ d) : avP (a c * (a d * (b c * b d))) = (-(1 / 6) : ℂ) • (sS * sS) := by
  have e : a c * (a d * (b c * b d)) = word [nn c 0, nn d 0, nn c 1, nn d 1] := by simp [word, nn0, nn1]
  have s (p : Equiv.Perm (Fin 3)) : ((Equiv.Perm.sign p : ℤ) : ℂ) ^ 4 = 1 := by
    have : ((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign p : ℤ) : ℂ) = 1 := by exact_mod_cast congrArg (Int.cast (R := ℂ)) (sign_sq p)
    linear_combination (((Equiv.Perm.sign p : ℤ) : ℂ) ^ 2 + 1) * this
  have t (p : Equiv.Perm (Fin 3)) : word ([nn c 0, nn d 0, nn c 1, nn d 1].map (pm p)) = a (p c) * (a (p d) * (b (p c) * b (p d))) := by
    change word [nn (p c) 0, nn (p d) 0, nn (p c) 1, nn (p d) 1] = _
    simp [word, nn0, nn1]
  rw [e, avP_word]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, s, one_smul, t]
  rw [sum_perm_two (fun c d => a c * (a d * (b c * b d))) (fun c => by beta_reduce; rw [← mul_assoc, a, lam, self, zero_mul]) hn,
    square, smul_neg, neg_smul, neg_neg]

theorem four (c d e f : Fin 3) : T (a c * (a d * (b e * b f))) ∈ M := by
  by_cases hcd : c = d
  · rw [hcd, ← mul_assoc, a, lam, self, zero_mul, map_zero]; exact zero_mem _
  by_cases hef : e = f
  · rw [hef, b, lam, self, mul_zero, mul_zero, map_zero]; exact zero_mem _
  have key : ∀ c d e f, c ≠ d → e ≠ f → ∑ j, sgns j c * (sgns j d * (sgns j e * sgns j f)) = 0 ∨ (e = c ∧ f = d) ∨ (e = d ∧ f = c) := by decide
  have w : a c * (a d * (b e * b f)) = word [nn c 0, nn d 0, nn e 1, nn f 1] := by simp [word, nn0, nn1]
  have s2 : sS * sS ∈ M := Submodule.subset_span (by simp)
  rw [T, LinearMap.comp_apply, w, avD_word, ← w, map_smul]
  rcases key c d e f hcd hef with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, nn, h]; simp
  · rw [four' hcd]; exact M.smul_mem _ (M.smul_mem _ s2)
  · rw [show b e * b f = -(b f * b e) from od_od _ _, mul_neg, mul_neg, map_neg, four' hcd]
    exact M.smul_mem _ (M.neg_mem (M.smul_mem _ s2))

theorem two_mem (c d) (α β : Fin 2) (h : α ≠ β) : T (word [nn c α, nn d β]) ∈ M := by
  have s : sS ∈ M := Submodule.subset_span (by simp)
  refine (Submodule.span_le (p := M)).2 (Set.singleton_subset_iff.2 ?_) (av_two (nn c α) (nn d β))
  change ∑ c, (nn c α).letter * (nn c β).letter ∈ M
  fin_cases α <;> fin_cases β <;> first | exact absurd rfl h | skip
  · change ∑ c, (nn c 0).letter * (nn c 1).letter ∈ M
    simp only [nn0, nn1]; exact s
  · change ∑ c, (nn c 1).letter * (nn c 0).letter ∈ M
    simp only [nn0, nn1, anti, Finset.sum_neg_distrib]; exact M.neg_mem s

theorem four_mem (c d e f) (α β γ δ : Fin 2) (h : lws [nn c α, nn d β, nn e γ, nn f δ] = 0) : T (word [nn c α, nn d β, nn e γ, nn f δ]) ∈ M := by
  have sw (c d) (x : Alg) : b c * (a d * x) = -(a d * (b c * x)) := by rw [← mul_assoc, anti, neg_mul, mul_assoc]
  simp only [lws, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nlw_nn] at h
  fin_cases α <;> fin_cases β <;> fin_cases γ <;> fin_cases δ <;> first
    | exact absurd h (by decide)
    | (simp only [Fin.zero_eta, Fin.mk_one, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, nn0, nn1, sw, anti,
        mul_neg, neg_neg, map_neg]
       first | exact four _ _ _ _ | exact M.neg_mem (four _ _ _ _))

theorem word_memM {L : List Name} (hn : L ≠ []) (h4 : L.length ≤ 4) (h : ∀ l ∈ L, ∃ c α, l = nn c α) (h0 : lws L = 0) : T (word L) ∈ M := by
  match L, hn, h4, h, h0 with
  | [l], _, _, h, h0 =>
    obtain ⟨c, α, rfl⟩ := h l (by simp)
    simp only [lws, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nlw_nn] at h0
    fin_cases α <;> simp at h0
  | [l, l'], _, _, h, h0 =>
    obtain ⟨c, α, rfl⟩ := h l (by simp); obtain ⟨d, β, rfl⟩ := h l' (by simp)
    refine two_mem c d α β ?_
    rintro rfl
    simp only [lws, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nlw_nn] at h0
    fin_cases α <;> simp at h0
  | [l, l', m], _, _, h, h0 =>
    obtain ⟨c, α, rfl⟩ := h l (by simp); obtain ⟨d, β, rfl⟩ := h l' (by simp); obtain ⟨e, γ, rfl⟩ := h m (by simp)
    simp only [lws, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nlw_nn] at h0
    exact absurd h0 (by fin_cases α <;> fin_cases β <;> fin_cases γ <;> decide)
  | [l, l', m, m'], _, _, h, h0 =>
    obtain ⟨c, α, rfl⟩ := h l (by simp); obtain ⟨d, β, rfl⟩ := h l' (by simp)
    obtain ⟨e, γ, rfl⟩ := h m (by simp); obtain ⟨f, δ, rfl⟩ := h m' (by simp)
    exact four_mem c d e f α β γ δ h0
  | _ :: _ :: _ :: _ :: _ :: _, _, h4, _, _ => simp at h4

end Tw

/-- **The node `Twelve`.** -/
theorem twelve : Twelve := fun x h hl hr e => by
  have := fix_mem (T := Tw.T) (Tw.words h hl.lw hr e) (by rw [Tw.T, LinearMap.comp_apply, avD_inv (low_inv h), avP_inv (low_inv h)])
    fun L hL => Tw.word_memM hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
  obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.1 this
  exact ⟨a, b, e.symm⟩

example : Twelve := twelve

end Recon.Free

#print axioms Recon.Free.twelve
