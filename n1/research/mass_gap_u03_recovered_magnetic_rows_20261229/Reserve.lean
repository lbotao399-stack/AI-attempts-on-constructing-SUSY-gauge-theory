import Recovered.Metric

/-! Divide the radius between magnetic damping of winding words and genuine torus decay. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteCanonicalMass948
variable {T : RootedRoster k a}
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualFiniteSU2OverlapU01 (Site)
variable {P : BlockMap T n}

open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativeTorusWeight (torusWeight torusWeight_ge torusNatDist torusShift
  torusNatDist_le indexNatLength)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualMagneticGraphBound
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
variable {c : ℝ}

structure Reserve (P : BlockMap T n) (c : ℝ) where
  rate : ℝ
  d : T.X → T.X → ℝ
  hc : 0 ≤ c
  hr : 0 ≤ rate
  le : rate ≤ a
  ready : window n k rate
  hd : ∀ x y, 0 ≤ d x y
  short : ∀ x y, d x y ≤ T.d x y
  wind : charged T.F d T.ρ P.mark
  cost : ∀ x y, c*distance (P.sites.symm x) (P.sites.symm y) + rate*d x y ≤ a*T.d x y

def half (u : span P) (hc : 0 ≤ c) (v : 4*c + b ≤ a) (hb : 0 ≤ b)
    (h : window n k b) : Reserve P c where
  rate := b
  d := T.d
  hc := hc
  hr := hb
  le := by linarith only [v,hc]
  ready := h
  hd := T.d_nonneg
  short := fun _ _ => le_rfl
  wind := P.lengths
  cost := by
    intro x y
    have w := u (P.sites.symm x) (P.sites.symm y)
    simp only [Equiv.apply_symm_apply] at w
    linarith only [mul_le_mul_of_nonneg_left w hc,
      mul_le_mul_of_nonneg_right v (T.d_nonneg x y)]

def full (u : span P) (hc : 0 ≤ c) (v : 4*c ≤ a) (h : window n k a)
    (w : ∀ x m, (P.mark m).long = true → (n:ℝ) ≤ T.ρ x m) : Reserve P c where
  rate := a
  d := fun _ _ => 0
  hc := hc
  hr := by linarith only [v,hc]
  le := le_rfl
  ready := h
  hd := fun _ _ => le_rfl
  short := T.d_nonneg
  wind := intrinsic _ (fun _ _ => le_rfl) w
  cost := by
    intro x y
    have f := u (P.sites.symm x) (P.sites.symm y)
    simp only [Equiv.apply_symm_apply] at f
    linarith only [mul_le_mul_of_nonneg_left f hc,
      mul_le_mul_of_nonneg_right v (T.d_nonneg x y)]

#print axioms XuGap.MagneticGrid.Recovered.Reserve
#print axioms XuGap.MagneticGrid.Recovered.half
#print axioms XuGap.MagneticGrid.Recovered.full

end XuGap.MagneticGrid.Recovered
end
