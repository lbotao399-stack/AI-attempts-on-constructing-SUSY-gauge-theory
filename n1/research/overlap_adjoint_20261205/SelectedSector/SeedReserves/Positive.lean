import SeedReserves.Tallies

/-! Sum the disjoint parts of the exact positive owner lower bound. The column costs and the very large reserve are available simultaneously. -/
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
variable (h : Floor X f W c a b d)
variable (Af : Finset F) (Ab : Finset B) (Ac : Finset C)

def count (f W δ : ℝ) : ℕ :=
  (paid Af (rf X) (f*X.t)).card + (paid Ab (rn X) (W*X.t)).card +
    4*(between Ac (rc X) X.tc δ).card

def many (u : ℝ) : ℕ := (above Af (rf X) u).card + (above Ab (rn X) u).card

def charge (W b d : ℝ) := b*X.t*mass Af (rf X) X.t + d*X.t*mass Ab (rn X) (2*(W*X.t))

omit [Fintype B] [Fintype C] [Fintype K] in
include h in
theorem positive [DecidableEq F] (δ : ℝ) (hf : X.t ≤ u) (hn : 2*(W*X.t) ≤ u) :
    3*c*X.t^2*count X Af Ab Ac f W δ +
      charge X Af Ab W b d + a*X.t*u*many X Af Ab u ≤
        positiveOwner X Af Ab Ac f W δ := by
  have e := total (s := Af) (v := rf X) (x := f*X.t) (y := X.t) (u := u)
    (P := 3*c*X.t^2) (Q := b*X.t) (R := a*X.t*u)
    (price := fun p => weakSeedReserve X f p +
      if X.t < rf X p then X.bf*X.t/4*rf X p else 0)
    (fun p _ => fine X h hf p)
  have n := total (s := Ab) (v := rn X) (x := W*X.t) (y := 2*(W*X.t)) (u := u)
    (P := 3*c*X.t^2) (Q := d*X.t) (R := a*X.t*u)
    (price := noiseReserve X W) (fun i _ => noise X h hn i)
  have q := Finset.sum_le_sum (s := Ac) (fun i _ => medium X h δ i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum] at e
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at q
  unfold positiveOwner
  rw [native]
  unfold count charge many mass between above at *
  unfold rc rf at *
  push_cast
  linarith only [e,n,q]

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.count
#print axioms XuGap.SeedReserves.many
#print axioms XuGap.SeedReserves.charge
#print axioms XuGap.SeedReserves.positive
