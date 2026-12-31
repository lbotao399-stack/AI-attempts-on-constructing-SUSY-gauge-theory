import ChargeLimit.GapAxis

/-! The central gap of an even word can be exceptional.
It is filled first, using analyticity on the axes only.
All other coordinates can then be filled in any order. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Gaps

variable {F : Family} {m n k : ℕ} {j : Slot n} {u : Points n} {f : Points n → ℂ}

def LinesThrough (F : Family) (n m : ℕ) := ∀ (j : Slot n) (u : Points n),
  Short m j ∨ u = 0 → Regular (lines F j u)

lemma axes (hd : Derivatives F) (hp : Plane F)
    (hn : n ≤ 2*m+2) (ha : LinesThrough F n m)
    (hz : ∀ j : Slot n, Short m j → u j = 0) : ZeroAt F u := by
  by_cases hu : u = 0
  · exact hu.symm ▸ hp n
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  rw [only_middle hn hz hi]
  exact (hp n).move hd (ha i 0 (.inr rfl)) (u i)

lemma fill (hd : Derivatives F) (hp : Plane F)
    (hn : n ≤ 2*m+2) (ha : LinesThrough F n m) (s : Finset (Slot n))
    (hz : ∀ j ∉ s, Short m j → u j = 0) : ZeroAt F u := by
  induction s using Finset.induction_on generalizing u with
  | empty => exact axes hd hp hn ha (fun j => hz j (Finset.notMem_empty _))
  | @insert i s _ ih =>
    by_cases hi : Short m i
    · have h0 : ZeroAt F (Function.update u i 0) := by
        apply ih
        intro j hj h
        by_cases hji : j = i
        · simp [hji]
        rw [Function.update_of_ne hji]
        exact hz j (by simp [hj,hji]) h
      have he := h0.move hd (ha i _ (.inl hi)) (u i)
      rwa [Function.update_idem,Function.update_eq_self] at he
    · exact ih (fun j hj h => hz j
        (by simp [hj,show j ≠ i from fun he => hi (he ▸ h)]) h)

theorem advance (hd : Derivatives F) (hp : Plane F)
    (ha : ∀ n, n ≤ 2*m+2 → LinesThrough F n m) : Through F (2*m+2) := by
  intro n hn u
  exact fill hd hp hn (ha n hn) Finset.univ (by simp)

def Vanishes (F : Family) := ∀ n (u : Points n), ZeroAt F u

theorem induction (hd : Derivatives F) (hp : Plane F)
    (ha : ∀ m, Through F (2*m) → ∀ n, n ≤ 2*m+2 → LinesThrough F n m) :
    Vanishes F := by
  have h : ∀ m, Through F (2*m) := by
    intro m
    induction m with
    | zero =>
      intro n hn u
      have e : n = 0 := by omega
      subst n
      rw [show u = 0 from funext fun i => Fin.elim0 i]
      exact hp 0
    | succ m ih =>
      rw [Nat.mul_succ]
      exact advance hd hp (ha m ih)
  exact fun n u => h n n (by omega) u

end ChargeLimit.Heat.Gaps
