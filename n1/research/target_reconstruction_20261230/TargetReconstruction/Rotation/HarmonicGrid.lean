import TargetReconstruction.Rotation.HarmonicCircle

/-! # Uniqueness from a grid on the two hemispheres -/

namespace TargetReconstruction.Rotation.Harmonic
open Complex Polynomial Finset
noncomputable section

structure Grid (N : ℕ) where
  node : Fin (N+1) → ℝ
  inj : Function.Injective node
  small : ∀ j, node j ^ 2 < 1 / 16

lemma grid_exists (N : ℕ) : Nonempty (Grid N) := by
  let e := Set.Infinite.natEmbedding _ (Set.Ioo_infinite (show (0 : ℝ) < 1/4 by norm_num))
  refine ⟨fun j => (e j.val).val, ?_, ?_⟩
  · exact fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  · intro j
    obtain ⟨hl,hr⟩ := (e j.val).property
    nlinarith

namespace Grid
variable {N : ℕ} (v : Grid N)

abbrev Index (N : ℕ) := Fin 3 → Fin (N+1)

def nodes (a : Index N) : Base := fun i => v.node (a i)

lemma injOn : Set.InjOn (fun j => (v.node j : ℂ)) (↑(univ : Finset (Fin (N+1)))) :=
  fun _ _ _ _ h => v.inj (ofReal_injective h)

private lemma poly_eq {p q : ℂ[X]} (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (he : ∀ j, p.eval (v.node j : ℂ) = q.eval (v.node j : ℂ)) : p = q := by
  apply eq_of_degrees_lt_of_eval_index_eq _ v.injOn
  · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simpa using hp))
  · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simpa using hq))
  · exact fun j _ => he j

private lemma two_values {a b c d z : ℂ} (hz : z ≠ 0)
    (h : a + z*b = c + z*d) (h' : a + -z*b = c + -z*d) : a = c ∧ b = d := by
  constructor
  · linear_combination h / 2 + h' / 2
  · apply mul_left_cancel₀ hz
    linear_combination h / 2 - h' / 2

private lemma extend {f g : Base → ℝ → ℂ} (hf : Sections N f) (hg : Sections N g)
    {x : Base} {y : ℝ} (hxy : (∑ i, x i ^ 2) + y ^ 2 = 1)
    (i : Fin 3) (hi : 1 / 16 ≤ x i ^ 2 + y ^ 2)
    (H : ∀ j z, v.node j ^ 2 + z ^ 2 = x i ^ 2 + y ^ 2 →
      f (Function.update x i (v.node j)) z = g (Function.update x i (v.node j)) z) :
    f x y = g x y := by
  obtain ⟨p,q,hp,hq,ef⟩ := hf x y hxy i (by linarith)
  obtain ⟨p',q',hp',hq',eg⟩ := hg x y hxy i (by linarith)
  have e (j) : p.eval (v.node j : ℂ) = p'.eval (v.node j : ℂ) ∧
      q.eval (v.node j : ℂ) = q'.eval (v.node j : ℂ) := by
    let z := Real.sqrt (x i ^ 2 + y ^ 2 - v.node j ^ 2)
    have hpos : 0 < x i ^ 2 + y ^ 2 - v.node j ^ 2 := by linarith [v.small j]
    have hz : v.node j ^ 2 + z ^ 2 = x i ^ 2 + y ^ 2 := by
      rw [Real.sq_sqrt hpos.le]; ring
    have hz' : v.node j ^ 2 + (-z) ^ 2 = x i ^ 2 + y ^ 2 := by rw [neg_sq, hz]
    apply two_values (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
    · rw [← ef _ _ hz, ← eg _ _ hz, H j z hz]
    · rw [← ofReal_neg, ← ef _ _ hz', ← eg _ _ hz', H j (-z) hz']
  have ep := v.poly_eq hp hp' fun j => (e j).1
  have eq := v.poly_eq hq hq' fun j => (e j).2
  have e1 := ef (x i) y rfl
  have e2 := eg (x i) y rfl
  rw [Function.update_eq_self, ep, eq] at e1
  rw [Function.update_eq_self] at e2
  exact e1.trans e2.symm

private lemma large {x : Base} {y : ℝ} (hxy : (∑ i, x i ^ 2) + y ^ 2 = 1)
    {s : Finset (Fin 3)} (hs : s.Nonempty)
    (hx : ∀ i ∉ s, x i ^ 2 < 1 / 16) :
    ∃ i ∈ s, 1 / 16 ≤ x i ^ 2 + y ^ 2 := by
  by_contra! h
  obtain ⟨i,hi⟩ := hs
  have hsmall (j) : x j ^ 2 ≤ 1 / 16 := by
    by_cases hj : j ∈ s
    · linarith [h j hj, sq_nonneg y]
    · exact (hx j hj).le
  have hsum := sum_le_card_nsmul univ (fun j => x j ^ 2) (1/16) (fun j _ => hsmall j)
  norm_num [nsmul_eq_mul] at hsum
  linarith [h i hi, sq_nonneg (x i)]

/-- Remove one free coordinate at a time, keeping the other grid coordinates fixed. -/
lemma unique {f g : Base → ℝ → ℂ} (hf : Sections N f) (hg : Sections N g)
    (H : ∀ a y, (∑ i, v.nodes a i ^ 2) + y ^ 2 = 1 → f (v.nodes a) y = g (v.nodes a) y)
    (x : Base) (y : ℝ) (hxy : (∑ i, x i ^ 2) + y ^ 2 = 1) : f x y = g x y := by
  suffices ∀ s : Finset (Fin 3), ∀ u z, (∑ i, u i ^ 2) + z ^ 2 = 1 →
      (∀ i ∉ s, ∃ j, u i = v.node j) → f u z = g u z from
    this univ x y hxy (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro u z huz hu
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have hn (i) := hu i (by simp)
      choose a ha using hn
      have : u = v.nodes a := funext ha
      subst u
      exact H a z huz
    obtain ⟨i,hi,hr⟩ := large huz hs (by
      intro k hk
      obtain ⟨j,hj⟩ := hu k hk
      rw [hj]
      exact v.small j)
    apply v.extend hf hg huz i hr
    intro j t ht
    apply ih _ (erase_ssubset hi)
    · rw [update_sq]
      linarith
    · intro k hk
      by_cases h : k = i
      · subst k
        exact ⟨j, Function.update_self ..⟩
      rw [Function.update_of_ne h]
      exact hu k fun hk' => hk (mem_erase.mpr ⟨h,hk'⟩)

end Grid
end
end TargetReconstruction.Rotation.Harmonic
