import ChargeLimit.CloverLoop

/-! All signed coordinate permutations. On the coarse torus
axis reversal is x ↦ −x−1, so the embedding 2x+1 intertwines
it with ordinary reversal on the fine torus. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite

structure Axes where
  perm : Equiv.Perm (Fin 4)
  rev : Fin 4 → Bool

namespace Axes
variable (R : Axes)

def fine (x : Lattice N) : Lattice N := fun i =>
  let j := R.perm.symm i
  if R.rev j then -x j else x j

def coarse (x : Lattice N) : Lattice N := fun i =>
  let j := R.perm.symm i
  if R.rev j then -x j - 1 else x j

@[simp] lemma fine_value (x : Lattice N) (i : Fin 4) :
    R.fine x (R.perm i) = if R.rev i then -x i else x i := by
  simp [fine]

@[simp] lemma coarse_value (x : Lattice N) (i : Fin 4) :
    R.coarse x (R.perm i) = if R.rev i then -x i - 1 else x i := by
  simp [coarse]

lemma odd_reflect (x : ZMod N.val) :
    (↑(2*(-x-1).val + 1 : ℕ) : ZMod (N*2 : ℕ+).val) =
      -(↑(2*x.val + 1 : ℕ) : ZMod (N*2 : ℕ+).val) := by
  have hd : N.val ∣ (-x-1).val + x.val + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one]
    ring
  rw [← add_eq_zero_iff_eq_neg,← Nat.cast_add,ZMod.natCast_eq_zero_iff,
    show 2*(-x-1).val + 1 + (2*x.val + 1) = ((-x-1).val+x.val+1)*2 by ring]
  exact mul_dvd_mul_right hd 2

theorem odd (x : Lattice N) : R.fine (fineSite x) = fineSite (R.coarse x) := by
  funext i
  obtain ⟨j,rfl⟩ := R.perm.surjective i
  rw [fine_value]
  simp only [fineSite,coarse_value]
  cases R.rev j
  · rfl
  exact (odd_reflect (N:=N) (x j)).symm

lemma fine_add (x y : Lattice N) : R.fine (x+y) = R.fine x + R.fine y := by
  funext i
  obtain ⟨j,rfl⟩ := R.perm.surjective i
  simp only [fine_value,Pi.add_apply]
  split <;> abel

lemma fine_step (i : Fin 4) (s : Bool) :
    R.fine (step (N:=N) i s) = step (R.perm i) (s ^^ R.rev i) := by
  funext j
  obtain ⟨r,rfl⟩ := R.perm.surjective j
  rw [fine_value]
  by_cases h : r = i
  · subst r
    cases s <;> cases R.rev i <;> simp [step,unitStep]
  have hp := R.perm.injective.ne h
  cases s <;> cases R.rev i <;> simp [step,unitStep,h,hp]

end Axes
end ChargeLimit.Clover
