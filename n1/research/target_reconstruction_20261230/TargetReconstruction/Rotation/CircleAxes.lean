import TargetReconstruction.Rotation.CirclePair

/-! # Moving each quarter of a coordinate circle to the time axis -/

namespace TargetReconstruction.Rotation
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate Real
noncomputable section
namespace Arc


variable {K : Pair} {M : ℕ} {x : ℝ → Space} {i j : Fin 4} {r d : ℝ}

private lemma turn_apply (hi : i ≠ 3) (v : Space) (l : Fin 4) :
    moved (quarterTurn i 3) v l = if l = 3 then v i else if l = i then -v 3 else v l := by
  change (∑ k, quarterTurn i 3 l k * v k) = _
  by_cases h : l = 3
  · subst l
    rw [Finset.sum_eq_single i]
    · simp [quarterTurn]
    · intro k _ hk
      by_cases he : k = 3
      · simp [he, quarterTurn, hi.symm]
      · simp [quarterTurn, hk, he, Ne.symm he]
    · simp
  by_cases h' : l = i
  · subst l
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · simp [quarterTurn, hi, hi.symm]
    · intro k _ hk
      by_cases he : k = i
      · simp [quarterTurn, he, hi]
      · simp [quarterTurn, he, Ne.symm he, hk]
    · simp
  rw [Finset.sum_eq_single l]
  · simp [quarterTurn, h, h']
  · intro k _ hk
    simp [quarterTurn, h, h', hk.symm]
  · simp

private lemma Curve.nonzero (hx : Curve x i j r d) (t : ℝ) : x t ≠ 0 := by
  intro e
  have hc := hx.fst t
  have hs := hx.snd t
  rw [e] at hc hs
  have hd : d ≠ 0 := abs_pos.mp (hx.size.symm ▸ hx.pos)
  have c : Real.cos t = 0 := (mul_eq_zero.mp hc.symm).resolve_left hx.pos.ne'
  have s : Real.sin t = 0 := (mul_eq_zero.mp hs.symm).resolve_left hd
  simpa [c, s] using Real.sin_sq_add_cos_sq t

private lemma Curve.turned (hx : Curve x i j r d) (hi : i ≠ 3) :
    ∃ k e, Curve (fun t => moved (quarterTurn i 3) (x t)) 3 k r e := by
  by_cases hj : j = 3
  · subst j
    refine ⟨i, -d, hi.symm, hx.pos, by simpa using hx.size, ?_, ?_, ?_⟩
    · simp [turn_apply hi, hx.fst]
    · simp [turn_apply hi, hi, hx.snd]
    · intro l h h' t
      simp [turn_apply hi, h, h', hx.fixed l h' h t]
  refine ⟨j, d, (Ne.symm hj), hx.pos, hx.size, ?_, ?_, ?_⟩
  · simp [turn_apply hi, hx.fst]
  · simp [turn_apply hi, hj, hx.ne.symm, hx.snd]
  · intro l h h' t
    by_cases e : l = i
    · simp [e, turn_apply hi, hi, hx.fixed 3 hi.symm (Ne.symm hj) t]
    · simp [turn_apply hi, h, e, hx.fixed l e h' t]

private lemma on_axis (h : StressPair K) (hg : Growth K M) (hx : Curve x i j r d)
    (a b c l : Fin 4) : Good M (fun t => K a b c l (x t)) := by
  by_cases hi : i = 3
  · subst i
    exact good_pair h hg hx _ _ _ _
  obtain ⟨k, e, hy⟩ := hx.turned hi
  let Q := quarterTurn i 3
  apply (good_sum (fun μ t => ∑ ν, ∑ κ, ∑ m,
    ((Q μ a * Q ν b * Q κ c * Q m l : ℝ) : ℂ) *
      K μ ν κ m (moved Q (x t))) ?_).congr
  · exact fun t _ => (h.turn i 3 hi a b c l _ (hx.nonzero t)).symm
  intro μ
  refine good_sum (fun ν t => ∑ κ, ∑ m, _) ?_
  intro ν
  refine good_sum (fun κ t => ∑ m, _) ?_
  intro κ
  refine good_sum (fun m t => _) ?_
  intro m
  exact (good_pair h hg hy μ ν κ m).mul _

private def Centered (x : ℝ → Space) :=
  ∃ (i j : Fin 4) (r d : ℝ), Curve x i j r d ∨ Curve (fun t => -x t) i j r d

private lemma next (hx : Curve x i j r d) : Centered (fun t => x (t + π/2)) := by
  rcases le_total 0 d with hd | hd
  · have e : d = r := (abs_of_nonneg hd).symm.trans hx.size
    refine ⟨j, i, r, -r, Or.inl ⟨hx.ne.symm, hx.pos, by simp [abs_of_pos hx.pos], ?_, ?_, ?_⟩⟩
    · simp [hx.snd, Real.sin_add_pi_div_two, e]
    · simp [hx.fst, Real.cos_add_pi_div_two]
    · intro l hl hi t
      exact (hx.fixed l hi hl _).trans (hx.fixed l hi hl _).symm
  · have e : -d = r := (abs_of_nonpos hd).symm.trans hx.size
    refine ⟨j, i, r, r, Or.inr ⟨hx.ne.symm, hx.pos, abs_of_pos hx.pos, ?_, ?_, ?_⟩⟩
    · simp [hx.snd, Real.sin_add_pi_div_two, ← neg_mul, e]
    · simp [hx.fst, Real.cos_add_pi_div_two]
    · intro l hl hi t
      simp [hx.fixed l hi hl]

private lemma Centered.shift (hx : Centered x) (k : ℕ) :
    Centered (fun t => x (t + k * (π / 2))) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have e (t : ℝ) : t + ((k+1 : ℕ) : ℝ) * (π / 2) = t + π/2 + k * (π/2) := by
      push_cast
      ring
    simp_rw [e]
    obtain ⟨i, j, r, d, h | h⟩ := ih
    · exact next h
    obtain ⟨i', j', r', d', h' | h'⟩ := next h
    · exact ⟨i', j', r', d', Or.inr h'⟩
    · exact ⟨i', j', r', d', Or.inl (by simpa using h')⟩

private lemma Centered.good (hx : Centered x) (h : StressPair K) (hg : Growth K M)
    (a b c l : Fin 4) : Good M (fun t => K a b c l (x t)) := by
  obtain ⟨i, j, r, d, hy | hy⟩ := hx
  · exact on_axis h hg hy _ _ _ _
  apply (on_axis h hg hy c l a b).congr
  intro t _
  simpa using h.exchange c l a b _ (hy.nonzero t)

lemma on_circle (h : StressPair K) (hg : Growth K M) (hx : Curve x i j r d)
    (a b c l : Fin 4) : Trigonometric M (fun t => K a b c l (x t)) := by
  have cen : Centered x := ⟨i, j, r, d, Or.inl hx⟩
  apply finiteArcs
  · intro t
    have e : x (t + 2 * π) = x t := by
      ext k
      by_cases hi : k = i
      · simp [hi, hx.fst]
      by_cases hj : k = j
      · simp [hj, hx.snd]
      exact (hx.fixed k hi hj _).trans (hx.fixed k hi hj _).symm
    rw [e]
  intro k
  let u := (k : ℝ) * (π/2)
  obtain ⟨F, C, hp, hb⟩ := (cen.shift k.val).good h hg a b c l
  have sub (z : ℂ) (hz : |z.re - u| < 1) : z - u ∈ strip 0 := by
    simpa [strip] using hz
  refine ⟨fun z => F (z - u), C, hp.2.2.2.1.comp
    (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => z - u) _) (fun z hz => sub z hz), ?_, ?_⟩
  · intro t ht
    change F ((t : ℂ) - u) = _
    rw [← ofReal_sub, hp.2.2.2.2 _ (by simpa [strip, u] using ht)]
    simp [u]
  · intro z hz
    simpa using hb _ (sub z hz)

end Arc
end
end TargetReconstruction.Rotation
