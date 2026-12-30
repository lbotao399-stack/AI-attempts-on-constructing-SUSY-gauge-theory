import XuGap.WardDefectSelection

/-!
# The sharp vacuum bound for each index sector
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.WardGram
open XuGap.ActualFilledCenteredNative948
namespace XuGap.WardDefect

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig) (m : ℝ)

theorem bare_empty : LatticeGap.berezin U m 1 = vacuum U m := by
  have h := WardContact.ordinary_word U m []
  rw [WardContact.letters,List.map_nil,List.prod_nil] at h
  apply h.trans
  rw [← fieldWord_empty]
  congr 1
  funext i
  exact Fin.elim0 i

theorem vacuum_clip (hu : gaugeDensity r.beta U ≠ 0)
    {t : ℝ} (ht : 0 < t) (hm : 0 ≤ m) (hmt : m ≤ t)
    {p : ℕ} (hp : 0 < p) :
    ‖vacuum U m‖ ≤ pressure (kernel U m) p t *
      Real.sqrt ((m/t) ^ (indexValue r U).natAbs) := by
  have h := selection r U m (k := 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    hu (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) ht hm hmt hp
  simpa [mismatch,centered_empty,bare_empty] using h

#print axioms XuGap.WardDefect.bare_empty
#print axioms XuGap.WardDefect.vacuum_clip

end XuGap.WardDefect
