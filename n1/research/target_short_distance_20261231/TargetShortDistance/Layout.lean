import TargetShortDistance.Pack
import TargetShortDistance.Bumps

/-! A reflected bilinear pair and four equally spaced windows for the fermionic fields. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def base : Space := -time
def lo (p : ℕ) : Test := testAt p base
def hi (p : ℕ) : Test := reflected (lo p)

theorem pair_reflect (p : ℕ) (x : Space) : hi p (flip x) = conj (lo p x) := by
  rw [hi,reflected_apply,involution]

theorem pair_mass (p : ℕ) : ∫ x, lo p x ≠ 0 := by
  rw [lo,testAt_integral]
  exact one_ne_zero

theorem lo_time {p : ℕ} {x : Space} (hx : x ∈ tsupport (lo p)) :
    |x 3 + 1| ≤ 1/4 := by
  simpa [base,time] using narrow (z := base) (p := p) hx

theorem hi_time {p : ℕ} {x : Space} (hx : x ∈ tsupport (hi p)) :
    |x 3 - 1| ≤ 1/4 := by
  rw [hi,reflected_support] at hx
  have h := lo_time (p := p) (x := flip x) hx
  rwa [reverse_time,show -x 3 + 1 = -(x 3 - 1) by ring,abs_neg] at h

theorem pair_sep (p : ℕ) : Separated (hi p) (lo p) := by
  have h : HasCompactSupport (lo p) := testAt_compact p base
  refine ⟨compact_reflected h,h,fun x hx y hy => ?_⟩
  linarith [(abs_le.mp (hi_time hx)).1,(abs_le.mp (lo_time hy)).2]

theorem hi_bound (p : ℕ) : Below 2 (hi p) := by
  intro x hx
  linarith [(abs_le.mp (hi_time hx)).2]

theorem lo_bound (p : ℕ) : Below 2 (lo p) := by
  intro x hx
  linarith [(abs_le.mp (lo_time hx)).2]

def centre (i : Fin 4) : Space := (3 - (i.val:ℝ)) • time
def window (p : ℕ) (i : Fin 4) : Test := testAt p (centre i)

theorem centre_time (i : Fin 4) : centre i 3 = 3 - (i.val:ℝ) := by
  simp [centre,time]

theorem window_bound (p : ℕ) (i : Fin 4) : Below 4 (window p i) := by
  intro x hx
  have h := (abs_le.mp (narrow (z := centre i) (p := p) hx)).2
  rw [centre_time] at h
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem window_sep (p : ℕ) {i k : Fin 4} (e : i < k) :
    Separated (window p i) (window p k) := by
  refine ⟨testAt_compact _ _,testAt_compact _ _,fun x hx y hy => ?_⟩
  have h := (abs_le.mp (narrow (z := centre i) (p := p) hx)).1
  have h' := (abs_le.mp (narrow (z := centre k) (p := p) hy)).2
  rw [centre_time] at h h'
  have hik : (i.val:ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt e
  linarith

end
end TargetReconstruction.ShortTest
