import SectorGap.Window
import SectorGap.GridEnergy

/-!
# Comparing subtractions on the original ordinary law

Only the ordinary function and the continuation of the scalar enter
the comparison. The magnetic functions need no matching, no size
estimate and no witness here. The two witnesses need not agree.
-/

noncomputable section
open Set Metric LatticeGap LatticeDag.Energy
namespace SectorGap.Subtraction
open EnergyGrid

variable {fam : CouplingFamily} {S T : Disk fam}

structure Upper (S : Disk fam) : Prop where
  scalar : ∃ W : ℕ → ℕ → ℂ → ℂ,
    (∀ i N, DifferentiableOn ℂ (W i N) (ball 0 S.R)) ∧
    ∀ i N, ∀ x ∈ fam.I, W i N x = (S.w x i N : ℂ)
  bound : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (S.F i N) (ball 0 S.R) ∧
    ∀ z ∈ ball (0 : ℂ) S.R, ‖S.F i N z‖ ≤ Real.exp (M * v S i)

structure Ordinary (S : Disk fam) : Prop extends Upper S where
  anchor : OnePoint S

def Close (S T : Disk fam) : Prop :=
  ∃ C : ℝ, ∀ x ∈ fam.I, ∀ i N, |S.w x i N - T.w x i N| ≤ C * v S i

theorem ordinary {W : ℕ → ℕ → ℂ → ℂ} (f : Formulas S W)
    (s : PartitionSize S) (a : OnePoint S) : Ordinary S := by
  obtain ⟨M,b⟩ := s
  exact ⟨⟨⟨W,f.W_hol,f.W_eq⟩,M,fun i N => ⟨(b i N).1,fun z hz => ((b i N).2.2 z hz).1⟩⟩,a⟩

theorem same {W : ℕ → ℕ → ℂ → ℂ}
    (e : ∀ i N, ∀ x ∈ fam.I, W i N x = (S.w x i N : ℂ))
    (i N : ℕ) (x : ℝ) (hx : x ∈ fam.I) :
    Complex.exp (W i N x) * S.F i N x = (ZA fam x i N : ℂ) := by
  rw [e i N x hx,S.F_eq i N _ hx,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
    ← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]

/-- The upper estimate for T suffices in this direction. -/
theorem Ordinary.one_side (a : Ordinary S) (b : Upper T) (rad : S.R = T.R) :
    ∃ C : ℝ, ∀ i N, ∀ x ∈ fam.I, S.w x i N - T.w x i N ≤ C * v S i := by
  obtain ⟨U,dU,eU⟩ := a.scalar
  obtain ⟨W,dW,eW⟩ := b.scalar
  obtain ⟨M,s⟩ := a.bound
  obtain ⟨B,t⟩ := b.bound
  obtain ⟨A,atY⟩ := a.anchor
  rw [← rad] at dW t
  refine ⟨3 * (max M B + A),fun i N x hx => ?_⟩
  have eu (y : ℝ) (hy : y ∈ fam.I) : Complex.exp (U i N y) * S.F i N y =
      Complex.exp (W i N y) * T.F i N y :=
    (same eU i N y hy).trans (same eW i N y hy).symm
  have hz : ‖(x:ℂ)‖ ≤ S.R / 8 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (S.lo.trans hx.1)]
    exact hx.2.trans S.hi
  have pw {D : ℝ} (h : D ≤ max M B) :
      Real.exp (D * v S i) ≤ Real.exp (max M B * v S i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (volume S i).le)
  have m := Multiplier.change S.pos S.lo fam.lt S.hi (dU i N) (dW i N) (s i N).1 (t i N).1
    eu (fun z h => ((s i N).2 z h).trans (pw (le_max_left _ _)))
      (fun z h => ((t i N).2 z h).trans (pw (le_max_right _ _))) (atY i N) hz
  rw [eU i N x hx,eW i N x hx,Complex.ofReal_re,Complex.ofReal_re] at m
  exact m

theorem Ordinary.close (a : Ordinary S) (b : Ordinary T) (rad : S.R = T.R) : Close S T := by
  obtain ⟨C,h⟩ := a.one_side b.toUpper rad
  obtain ⟨D,k⟩ := b.one_side a.toUpper rad.symm
  refine ⟨max C D,fun x hx i N => abs_le.mpr ⟨?_,?_⟩⟩
  · have p : T.w x i N - S.w x i N ≤ max C D * v S i :=
      (k i N x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (volume S i).le)
    linarith
  · exact (h i N x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (volume S i).le)

theorem Close.symm (a : Close S T) : Close T S := by
  obtain ⟨C,h⟩ := a
  exact ⟨C,fun x hx i N => (abs_sub_comm _ _).trans_le (h x hx i N)⟩

end SectorGap.Subtraction

#print axioms SectorGap.Subtraction.ordinary
#print axioms SectorGap.Subtraction.same
#print axioms SectorGap.Subtraction.Ordinary.one_side
#print axioms SectorGap.Subtraction.Ordinary.close
#print axioms SectorGap.Subtraction.Close.symm
