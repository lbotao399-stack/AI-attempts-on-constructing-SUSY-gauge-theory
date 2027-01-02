import SeedReserves.Delay

/-! Uniform positive floors separate the pre-L linear charge and the post-L noise choice from the final delay. The lower threshold comparison in §7.2 pays the four incident sites of each medium flag witness. -/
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

structure Floor (f W c a b d : ℝ) : Prop where
  time : 0 < X.t
  compare : X.t/2 ≤ X.tc
  fine : 0 < f
  noise : 0 < W
  seed : 0 < c
  very : 0 < a
  direct : 0 ≤ X.cd
  linear : 0 ≤ X.bf
  strength : 0 ≤ X.κ
  coarse : 0 ≤ X.cdc
  fineSeed : 3*c ≤ X.cd*f^2/4
  strongSeed : 3*c ≤ X.bf/16
  noiseSeed : 3*c ≤ X.κ*W^2/16
  flagSeed : 12*c ≤ X.cdc/16
  fineExtra : a ≤ X.bf/16
  noiseExtra : a ≤ X.κ*W/16
  finePay : b ≤ X.bf/16
  noisePay : d ≤ X.κ*W/8

def seed (cd bf κ cdc f W : ℝ) :=
  min (cd*f^2/12) (min (bf/48) (min (κ*W^2/48) (cdc/192)))

def extra (bf κ W : ℝ) := min (bf/16) (κ*W/16)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero n] [NeZero m] in
theorem floor (ht : 0 < X.t) (hc : X.t/2 ≤ X.tc) (hf : 0 < f) (hW : 0 < W)
    (hcd : 0 < X.cd) (hbf : 0 < X.bf) (hk : 0 < X.κ) (hcc : 0 < X.cdc)
    (hb : b ≤ X.bf/16) (hd : d ≤ X.κ*W/8) :
    Floor X f W (seed X.cd X.bf X.κ X.cdc f W) (extra X.bf X.κ W) b d := by
  unfold seed extra
  refine ⟨ht,hc,hf,hW,by positivity,by positivity,hcd.le,hbf.le,hk.le,hcc.le,
    ?_,?_,?_,?_,min_le_left _ _,min_le_right _ _,hb,hd⟩
  all_goals rw [← le_div_iff₀' (by norm_num)]
  · exact le_trans (min_le_left _ _) (le_of_eq (by ring))
  · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (le_of_eq (by ring))
  · exact le_trans (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        (le_of_eq (by ring))
  · exact le_trans (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        (le_of_eq (by ring))

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.Floor
#print axioms XuGap.SeedReserves.seed
#print axioms XuGap.SeedReserves.extra
#print axioms XuGap.SeedReserves.floor
