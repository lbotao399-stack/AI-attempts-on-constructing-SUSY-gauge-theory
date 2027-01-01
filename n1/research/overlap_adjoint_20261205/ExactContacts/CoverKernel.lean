import ExactContacts.CoverRows
import ExactContacts.Fold
import ExactContacts.Fit

/-!
# Exact equality of the two pullbacks

A periodic-spin contraction after descent agrees with the original
antiperiodic-spin contraction before descent for any pair of stencils
of combined reach less than one period in each direction. An odd
total count on one axis gives zero independently of reach.
-/

noncomputable section
open scoped Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 SectorGap.LocalOrder
namespace ExactContacts.Cover

variable {n : ℕ} [NeZero n]

def kernel (U : Config (2*n)) (d f : List (Fin 4)) : Op (2*n) :=
  Magnetic.coverDiffs U d * Matrix.of (pairing (n := n)) * (Magnetic.coverDiffs U f)ᵀ

theorem bilinear (U : Config (2*n)) {d f : List (Fin 4)}
    (m : ∀ μ, d.count μ + f.count μ < n)
    (i j : Slot (2*n)) (e : i.1 = j.1) :
    kernel U d f i j = ExactContacts.kernel U d f i j := by
  have t : ∀ μ, d.count μ < n := fun μ => lt_of_le_of_lt (Nat.le_add_right _ _) (m μ)
  have s : ∀ μ, f.count μ < n := fun μ => lt_of_le_of_lt (Nat.le_add_left _ _) (m μ)
  simp only [kernel,ExactContacts.kernel,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [rows U d t,rows U f s]
  by_cases a : Magnetic.coverDiffs U d i l = 0
  · simp [a]
  by_cases b : Magnetic.coverDiffs U f j k = 0
  · simp [b]
  by_cases u : Magnetic.fold l.1 = Magnetic.fold k.1
  · have g : l.1 = k.1 := same_lift (r := fun μ => d.count μ) (s := fun μ => f.count μ)
      (reach a) (by rw [e]; exact reach b) m u
    rw [same g,e,g]
    have sq := sign_sq k.1 j.1
    linear_combination -Magnetic.coverDiffs U d i l * charge l k *
      Magnetic.coverDiffs U f j k * sq
  have w : l.1 ≠ k.1 := fun r => u (congrArg _ r)
  rw [off u]
  simp [charge,liftSpin,w]

theorem odd (he : Even n) (U : Config (2*n)) {d f : List (Fin 4)}
    {μ : Fin 4} (o : Odd (d.count μ + f.count μ))
    (i j : Slot (2*n)) (e : i.1 = j.1) :
    kernel U d f i j = 0 := by
  by_contra h
  obtain ⟨k,a,b⟩ := through h
  obtain ⟨l,c,t⟩ := through a
  have w : Magnetic.fold l.1 = Magnetic.fold k.1 := by
    by_contra u
    exact t (off u)
  have u := parity (even_two_mul _) c μ
  have v := parity (even_two_mul _) (show Magnetic.coverDiffs U f j k ≠ 0 from b) μ
  rw [← fold_parity he,e,w,fold_parity he] at u
  obtain ⟨s,z⟩ := o
  omega

end ExactContacts.Cover
