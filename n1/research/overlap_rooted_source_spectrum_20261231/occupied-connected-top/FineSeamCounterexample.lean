import ActualFineRootSeparation
namespace Step17Source.Occupied.ConnectedTop
noncomputable section
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open scoped BigOperators

def seamExampleX : Paper.Lattice (8:ℕ+) := fun i => if i=3 then 3 else 0
def seamExampleY : Paper.Lattice (8:ℕ+) := fun i => if i=3 then -3 else 0

/-- Strict interior alone at a fixed period is not the naïve Euclidean
distance lower bound for native torus paths. At period one both points
are strictly inside the centered box and have descending time 3/8,-3/8.
The actual doubled fine lattice has a connector of four steps (physical
length 1/4), whereas the Euclidean time separation is 3/4. -/
theorem actual_fine_seam_counterexample :
    Paper.position (1/8) seamExampleX 3=3/8 ∧
    Paper.position (1/8) seamExampleY 3= -(3/8) ∧
    (1/16:ℝ)*(torusNatDist 16 (Paper.fineSite seamExampleX) (Paper.fineSite seamExampleY):ℝ)≤1/4 := by
  refine ⟨?_,?_,?_⟩
  · change (1/8:ℝ)*((seamExampleX 3).valMinAbs:ℝ)=3/8
    rw [show (seamExampleX 3).valMinAbs=3 by decide]
    norm_num
  · change (1/8:ℝ)*((seamExampleY 3).valMinAbs:ℝ)= -(3/8)
    rw [show (seamExampleY 3).valMinAbs= -3 by decide]
    norm_num
  · let r : Index := fun i => if i=3 then 4 else 0
    have hr : torusShift 16 (Paper.fineSite seamExampleX) r=Paper.fineSite seamExampleY := by
      funext i
      fin_cases i <;> decide
    have h := torusNatDist_le 16 _ _ r hr
    have h4 : indexNatLength r=4 := by decide
    rw [h4] at h
    have h' : (torusNatDist 16 (Paper.fineSite seamExampleX) (Paper.fineSite seamExampleY):ℝ)≤4 := by exact_mod_cast h
    linarith
end
end Step17Source.Occupied.ConnectedTop

#print axioms Step17Source.Occupied.ConnectedTop.actual_fine_seam_counterexample
