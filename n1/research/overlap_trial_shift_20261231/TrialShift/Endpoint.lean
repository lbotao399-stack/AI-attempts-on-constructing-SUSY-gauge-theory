import TrialShift.Family
import LatticeOpen.Weaker

/-! Direct supply of the two inequalities of the original weak root. No inverse coupling argument. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

theorem endpoints {n m : ℕ} (A : Sample n) (B : Sample m)
    {l h κ : ℝ} {f g : ℝ → ℝ} (ra : A.reads κ l h f) (rb : B.reads κ l h g)
    (hc : 0 ≤ C) (k : A.test B l h C)
    {x : ℝ} (hx : x ∈ Icc (l+C) h) : g (x-C) ≤ f x ∧ f x ≤ g x := by
  have fx : x ∈ Icc l h := ⟨by linarith [hx.1],hx.2⟩
  have fy : x-C ∈ Icc l h := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have a := predict _ _ A.match_on A.within_box κ (target l h C) _ (ra.1 x fx)
  rw [A.identify ra fx] at a
  have z (y : ℝ) (hy : y ∈ Icc l h) : |f x - g y - (x-y-C/2)| ≤ C/2 := by
    have b := predict _ _ B.match_on B.within_box κ (mid l h) _ (rb.1 y hy)
    rw [B.identify rb hy] at b
    exact error k hx.1 hx.2 hy.1 hy.2 a b
  constructor
  · linarith [(abs_le.mp (z _ fy)).1]
  · linarith [(abs_le.mp (z _ fx)).2]

theorem weak {κ : ℝ} {A : ∀ _i n : ℕ, Sample n} (r : Registered F κ A)
    (hc : 0 ≤ C) (k0 : Tests F l K C A) : LatticeOpen.ShiftBounds F l K C := by
  intro i N x hx
  exact endpoints (A _ _) (A _ _) (r (i+l*K) N) (r i (N+K)) hc (k0 i N) hx

end TrialShift

#print axioms TrialShift.endpoints
#print axioms TrialShift.weak
