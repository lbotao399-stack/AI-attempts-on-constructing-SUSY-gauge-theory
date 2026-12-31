import ChargeLimit.GapIdentity

/-! The gap indexed by j precedes exactly n - (j + 1)
insertions. A gap is short if either of the two legs is short. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Gaps

abbrev Slot (n : ℕ) := Fin (n-1)
abbrev Points (n : ℕ) := Slot n → ℝ
abbrev Family := (n : ℕ) → Set (Points n → ℂ)

variable {F : Family} {m n k : ℕ} {j : Slot n} {u : Points n} {f : Points n → ℂ}

def first (j : Slot n) := j.val+1
def last (j : Slot n) := n-first j

def Short (m : ℕ) (j : Slot n) := first j ≤ m ∨ last j ≤ m

def sectionAt (j : Slot n) (u : Points n) (f : Points n → ℂ) (r : ℝ) :=
  f (Function.update u j r)

def lines (F : Family) (j : Slot n) (u : Points n) := sectionAt j u '' F n
def Derivatives (F : Family) := ∀ n (j : Slot n) (u : Points n), Closed (lines F j u)
def ZeroAt (F : Family) (u : Points n) := ∀ f ∈ F n, f u = 0
def Plane (F : Family) := ∀ n, ZeroAt F (0 : Points n)
def Through (F : Family) (k : ℕ) := ∀ n, n ≤ k → ∀ u : Points n, ZeroAt F u

theorem ZeroAt.move (hz : ZeroAt F u) (hd : Derivatives F)
    (ha : Regular (lines F j u)) (r : ℝ) : ZeroAt F (Function.update u j r) := by
  have h : ∀ g ∈ lines F j u, g (u j) = 0 := by
    rintro _ ⟨f,hf,rfl⟩
    simpa only [sectionAt,Function.update_eq_self] using hz f hf
  exact fun f hf => propagate (hd n j u) ha h (sectionAt j u f) ⟨f,hf,rfl⟩

theorem middle (hn : n ≤ 2*m+2) (hj : ¬ Short m j) : n = 2*m+2 ∧ j.val = m := by
  unfold Short first last at hj
  unfold first at hj
  omega

lemma only_middle (hn : n ≤ 2*m+2) (h : ∀ j : Slot n, Short m j → u j = 0)
    (hj : u j ≠ 0) : u = Function.update (0 : Points n) j (u j) := by
  ext1 i
  by_cases hij : i = j
  · simp [hij]
  rw [Function.update_of_ne hij,Pi.zero_apply]
  apply h
  by_contra hi
  exact hij (Fin.ext ((middle hn hi).2.trans
    (middle hn (fun he => hj (h j he))).2.symm))

end ChargeLimit.Heat.Gaps
