import XuGap.OriginalU05AnalyticJetZero851
namespace XuGap.NativeSchwartz
open Set

/-- Propagate all word jets from the thin plane along an arbitrary prescribed
order of the spatial separation coordinates.  The caller supplies the
one-variable analytic continuation only at the already reached slices. -/
theorem originalU05OrderedAnalyticJet851 {n : ℕ}
    {J : Type*} (jet : J → (Fin n → ℝ) → ℂ)
    (raise : J → Fin n → ℕ → J)
    (hzero : ∀ b, jet b 0 = 0)
    (hslice : ∀ k : Fin n, ∀ u : Fin n → ℝ, ∀ b : J,
      AnalyticOnNhd ℝ (fun t => jet b (fun i =>
        if i.val < k.val then u i else if i = k then t else 0)) univ)
    (hderiv : ∀ k : Fin n, ∀ u : Fin n → ℝ, ∀ b : J, ∀ m : ℕ,
      iteratedDeriv m (fun t => jet b (fun i =>
        if i.val < k.val then u i else if i = k then t else 0)) 0 =
      jet (raise b k m) (fun i => if i.val < k.val then u i else 0)) :
    ∀ b u, jet b u = 0 := by
  classical
  have hp : ∀ k : ℕ, k ≤ n → ∀ (b : J) (u : Fin n → ℝ), jet b (fun i =>
      if i.val < k then u i else 0) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk b u
      simpa using hzero b
    | succ k ih =>
      intro hk b u
      let j : Fin n := ⟨k, by omega⟩
      have hz (m : ℕ) := (hderiv j u b m).trans (ih (by omega) (raise b j m) u)
      have h := originalU05AnalyticJetZero851 _ (hslice j u b) hz (u j)
      convert h using 2
      funext i
      change (if i.val < k+1 then u i else 0) =
        (if i.val < k then u i else if i = j then u j else 0)
      by_cases hi : i.val < k
      · simp [hi, show i.val < k+1 by omega]
      · by_cases hj : i = j
        · subst i
          simp [j]
        · have hne : i.val ≠ k := fun h => hj (Fin.ext h)
          simp [hi,hj,show ¬i.val < k+1 by omega]
  intro b u
  simpa only [Fin.is_lt, if_true] using hp n le_rfl b u

#print axioms originalU05OrderedAnalyticJet851
end XuGap.NativeSchwartz
