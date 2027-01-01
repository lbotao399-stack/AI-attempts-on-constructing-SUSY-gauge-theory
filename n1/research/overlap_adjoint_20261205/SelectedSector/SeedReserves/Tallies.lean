import SeedReserves.Noise

/-! Only the literal physical chord tests determine the counts and tail sums. Strict inequalities at the two transitions leave the equality cases in the weak branch. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851 ActualOwnerFineAbsorption851
  ActualCompleteFineReserve851 ActualFailedSelectorWitnessPrice851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d : ℝ}

variable {I : Type}

def paid (s : Finset I) (v : I → ℝ) (t : ℝ) := s.filter fun i => t ≤ v i
def above (s : Finset I) (v : I → ℝ) (t : ℝ) := s.filter fun i => t < v i
def between (s : Finset I) (v : I → ℝ) (t δ : ℝ) := s.filter fun i => t < v i ∧ v i ≤ δ
def mass (s : Finset I) (v : I → ℝ) (t : ℝ) := ∑ i ∈ above s v t, v i

def rf (p : F) := chord (X.fineGroup p)
def rn (i : B) := chord (X.noiseGroup i)
def rc (i : C) := chord (X.coarseGroup i)

omit [Fintype B] [Fintype C] [Fintype K] [NeZero m] in
theorem native [DecidableEq F] (Af : Finset F) : S X ∩ Af = above Af (rf X) X.t := by
  classical
  ext p
  simp only [S,strong,above,rf,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]

theorem total {s : Finset I} {v : I → ℝ} {x u y P Q R : ℝ} {price : I → ℝ}
    (h : ∀ i ∈ s, (if x ≤ v i then P else 0) + (if y < v i then Q*v i else 0) +
      (if u < v i then R else 0) ≤ price i) :
    P*(paid s v x).card + Q*mass s v y + R*(above s v u).card ≤ ∑ i ∈ s, price i := by
  have a := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum] at a
  rw [mul_comm P,mul_comm R]
  exact a

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.paid
#print axioms XuGap.SeedReserves.above
#print axioms XuGap.SeedReserves.between
#print axioms XuGap.SeedReserves.mass
#print axioms XuGap.SeedReserves.rf
#print axioms XuGap.SeedReserves.rn
#print axioms XuGap.SeedReserves.rc
#print axioms XuGap.SeedReserves.native
#print axioms XuGap.SeedReserves.total
