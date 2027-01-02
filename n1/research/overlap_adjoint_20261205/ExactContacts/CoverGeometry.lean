import ExactContacts.Geometry
import LatticeGap.Xi.Ensemble

/-!
# Endpoints on the magnetic double cover

Lengths below one period in a coordinate single out one lift of
a folded endpoint. No choice of a fundamental domain for the source
is needed. The source may lie on either side of every seam.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Cover

variable {n : ℕ} [NeZero n]

def near (p q : Fin (2*n)) (r : ℕ) : Prop :=
  (p.val ≤ q.val+r ∧ q.val ≤ p.val+r) ∨
    2*n+p.val ≤ q.val+r ∨ 2*n+q.val ≤ p.val+r

def phase (p q : Fin (2*n)) : ℂ :=
  if p.val < q.val+n ∧ q.val < p.val+n then 1 else -1

omit [NeZero n] in
theorem near_swap (p q : Fin (2*n)) (r : ℕ) : near p q r ↔ near q p r := by
  unfold near
  omega

omit [NeZero n] in
theorem near_chain {p q t : Fin (2*n)} {r s : ℕ}
    (a : near p q r) (b : near q t s) : near p t (r+s) := by
  unfold near at *
  omega

theorem next_val (p : Fin (2*n)) :
    (p + 1).val = p.val + 1 ∨ (p.val + 1 = 2*n ∧ (p+1).val = 0) := by
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < 2*n by have := NeZero.ne n; omega)]
  by_cases b : p.val + 1 < 2*n
  · exact Or.inl (Nat.mod_eq_of_lt b)
  have e : p.val + 1 = 2*n := by omega
  exact Or.inr ⟨e,by rw [e,Nat.mod_self]⟩

theorem near_succ (p : Fin (2*n)) : near p (p+1) 1 := by
  have h := next_val p
  unfold near
  omega

omit [NeZero n] in
theorem residue (p : Fin (2*n)) : p.val % n = p.val ∨ p.val % n + n = p.val := by
  by_cases b : p.val < n
  · exact Or.inl (Nat.mod_eq_of_lt b)
  right
  rw [Nat.mod_eq_sub_mod (by omega : p.val ≥ n),
    Nat.mod_eq_of_lt (show p.val-n < n by omega)]
  omega

omit [NeZero n] in
theorem unique {p q : Fin (2*n)} {r : ℕ} (a : near p q r) (b : r < n)
    (h : p.val % n = q.val % n) : p = q := by
  apply Fin.ext
  have u := residue p
  have v := residue q
  unfold near at a
  omega

theorem fold_val (x : Site (2*n)) (μ : Fin 4) :
    (coord (Magnetic.fold x) μ).val = (coord x μ).val % n := by
  fin_cases μ <;> rfl

omit [NeZero n] in
theorem ext {x y : Site n} (h : ∀ μ, coord x μ = coord y μ) : x = y :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

theorem same_lift {x y z : Site (2*n)} {r s : Fin 4 → ℕ}
    (a : ∀ μ, near (coord x μ) (coord y μ) (r μ))
    (b : ∀ μ, near (coord x μ) (coord z μ) (s μ))
    (t : ∀ μ, r μ + s μ < n) (e : Magnetic.fold y = Magnetic.fold z) :
    y = z := by
  refine ext fun μ => unique (near_chain ((near_swap _ _ _).mp (a μ)) (b μ)) (t μ) ?_
  rw [← fold_val,← fold_val,e]

theorem fold_parity (he : Even n) (x : Site (2*n)) (μ : Fin 4) :
    (coord (Magnetic.fold x) μ).val % 2 = (coord x μ).val % 2 := by
  rw [fold_val]
  exact Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp he)

end ExactContacts.Cover
