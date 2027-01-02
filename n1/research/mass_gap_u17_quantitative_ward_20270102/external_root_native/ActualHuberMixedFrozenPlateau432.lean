import ActualCompoundSelectedRowsWindows432
import ActualOldNativeFrozenPlateauPhysicalExp432

/-! Source-only first compound specialization of the exact original
SU2 frozen plateau group identity. The true mixed-face geometry and
actual mandatory profile support receipts must prove hRel separately. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
open XuGap.ActualGeneratedSeedGeometry851
variable (N M : ℕ+) (L : ℕ) {Seed : Type*} [Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val

def actualHuberCompoundRawFrozenProfile432
    (Ubar UF : FineLink N → SU2) (dchart cfrozen t : ℝ) (χ : ℝ → ℝ)
    (q : FineCol N) : ℝ :=
  actualOldNativeFrozenLogProfile432
    (UF q.1 * (Ubar q.1)⁻¹) dchart cfrozen t χ q.2

theorem actualHuberCompoundFrozenPlateauRead432
    (sites : Seed → Finset (NativeSite M.val)) (cutN : Paper.Lattice N)
    (r : ℝ) (tree : FineLink N → Bool) (Ubar UF : FineLink N → SU2)
    (dchart cfrozen t Crel : ℝ) (χ : ℝ → ℝ) (e : FineLink N)
    (he : actualCompoundFrozenLink N M L sites cutN r tree e = true)
    (hd : dchart ≤ 1) (ht : 0 < t) (hf : 0 < cfrozen)
    (hRel : chord (UF e * (Ubar e)⁻¹) ≤ Crel * t)
    (hChart : Crel*t < dchart) (hscale : (Real.pi/2)*Crel ≤ cfrozen)
    (hχ : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → χ x = 1) :
    actualFrameExpGroup (fun c => compoundFrozenVec N M L sites cutN r tree
      (actualHuberCompoundRawFrozenProfile432 N Ubar UF dchart cfrozen t χ) (e,c))
      * Ubar e = UF e := by
  have hvec : (fun c => compoundFrozenVec N M L sites cutN r tree
      (actualHuberCompoundRawFrozenProfile432 N Ubar UF dchart cfrozen t χ) (e,c)) =
      (fun c => actualOldNativeFrozenLogProfile432 (UF e * (Ubar e)⁻¹) dchart cfrozen t χ c) := by
    funext c
    simp [compoundFrozenVec,he,actualHuberCompoundRawFrozenProfile432]
  rw [hvec]
  exact actualOldNativeFrozenPlateauFromRelativeCopy432 _ _ dchart cfrozen t Crel χ
    hd ht hf hRel hChart hscale hχ

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHuberCompoundFrozenPlateauRead432
