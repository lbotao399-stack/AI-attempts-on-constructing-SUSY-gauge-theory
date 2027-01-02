import Cutoff.Region
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace
open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber YM.CF.Vale
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
variable (β : ℝ) {c : SU2 → ℝ} (h : IsCutoff c)
variable (O : GaugeField (Domain m B) → Grassmann (mid m B))

/-- A scalar multiple of the genuine smooth Wilson weight, without hard masking.
The same nonzero scalar appears in every source coefficient. -/
def smoothVector (s : ℂ) (V : Config SU.group (Domain m B)) : Phys (mid m B) :=
  (s * (wilsonWeight β c ((configuration _).symm V):ℂ)) • changeM P V M

include a h in
theorem smooth_read (s : ℂ) (U : GaugeField (Domain m B)) :
    beamZ (mid m B) (acts (contactMark (opposite _) (O U))
      (smoothVector P M β (c:=c) s (configuration _ U))) * massIntegral (mid m B) =
      s * ((wilsonWeight β c U:ℂ) * reading O U) := by
  unfold smoothVector
  rw [MeasurableEquiv.symm_apply_apply,mark_read]
  by_cases w : wilsonWeight β c U = 0
  · simp [w,beamZ]
  have q := ordered_flow P M a (opposite _) U ((wilsonFamily _ β h).regular U w) (O U)
  rw [map_smul,beamZ,inner_smul_right,mul_assoc]
  have r : inner ℂ (mateK (mid m B)) (acts (orderedAction (opposite _) (O U))
      (changeM P (configuration _ U) M)) * massIntegral (mid m B) = reading O U := q.symm
  rw [r,mul_assoc]

/- The following integration theorem reuses the exact Haar transport of Integral.city_integral
and read_finite; no hard indicator or cutoff plateau. -/
include a h in
theorem smooth_integral (s : ℂ) :
    (∫ W, beamZ (mid m B) (acts
      (contactMark (opposite _) (O ((configuration _).symm W.1)))
      (smoothVector P M β (c:=c) s W.1)) ∂city (mid m B)) * massIntegral (mid m B) =
      s * latticeIntegral β c O := by
  let F (V : Config SU.group (Domain m B)) := beamZ (mid m B) (acts
      (contactMark (opposite _) (O ((configuration _).symm V)))
      (smoothVector P M β (c:=c) s V))
  change (∫ W, F W.1 ∂city _) * _ = _
  rw [city_integral,← integral_mul_const,read_integral,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change F (configuration _ U) * _ = _
  simp only [F,MeasurableEquiv.symm_apply_apply]
  exact smooth_read P M a β h O s U

end Paper.CutComparison
end
