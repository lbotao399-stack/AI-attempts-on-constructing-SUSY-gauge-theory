import Paper.Step02
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import XuGap.ActualFiniteSU2OverlapU01

/-! Exact extracted original coordinate and SU2 reindex core.
No occupied kernel proof or independent group map. -/
namespace Step17Source.Occupied.Reindex
noncomputable section
open Matrix Complex Paper
open scoped BigOperators Matrix.Norms.L2Operator
open XuGap.ActualSU2HaarU01 (mat)
variable (N : ℕ+)
instance : NeZero N.val := ⟨N.ne_zero⟩

abbrev SourceSite := XuGap.ActualFiniteSU2OverlapU01.Site N.val
abbrev SourceSlot := XuGap.ActualFiniteSU2OverlapU01.Slot N.val
abbrev SourceConfig := XuGap.ActualFiniteSU2OverlapU01.Config N.val

def coordinateEquiv : SourceSite N ≃ (Fin 4 → Fin N.val) where
  toFun := XuGap.ActualFiniteSU2OverlapU01.coord
  invFun := fun f => (f 0, f 1, f 2, f 3)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by intro f; funext i; fin_cases i <;> rfl

/-- The original seam lies on the last site. Shift every coordinate so that
it is exactly the owner seam, not an AP change in only one direction. -/
def siteEquiv (cut : Lattice N) : SourceSite N ≃ Lattice N :=
  (coordinateEquiv N).trans ((Equiv.piCongrRight fun _ => (ZMod.finEquiv N.val).toEquiv).trans
    (Equiv.addRight (cut + fun _ => 1)))

theorem site_apply (cut : Lattice N) (x : SourceSite N) (i : Fin 4) :
    siteEquiv N cut x i = ZMod.finEquiv N.val (XuGap.ActualFiniteSU2OverlapU01.coord x i) + cut i + 1 := by
  change ZMod.finEquiv N.val (XuGap.ActualFiniteSU2OverlapU01.coord x i) + (cut i + 1) = _
  abel

def slotEquiv (cut : Lattice N) : SourceSlot N ≃ Component N :=
  Equiv.prodCongr (siteEquiv N cut) (Equiv.refl _)

/-- Exact conversion of a Paper SU(2) link to the original group subtype. -/
def sourceLink (g : Paper.SU2) : XuGap.ActualSU2HaarU01.SU2 :=
  ⟨⟨g.val, (mem_specialUnitaryGroup_iff.mp g.property).1⟩,
    (mem_specialUnitaryGroup_iff.mp g.property).2⟩

@[simp] theorem sourceLink_mat (g : Paper.SU2) : mat (sourceLink g) = g.val := rfl

def sourceConfig (cut : Lattice N) (U : GaugeField N) : SourceConfig N :=
  fun l => sourceLink (U (siteEquiv N cut l.1,l.2))

theorem advance_coord (x : SourceSite N) (i j : Fin 4) :
    XuGap.ActualFiniteSU2OverlapU01.coord (XuGap.ActualFiniteSU2OverlapU01.advance x i) j =
    XuGap.ActualFiniteSU2OverlapU01.coord x j + if j=i then 1 else 0 := by
  rcases x with ⟨a,b,c,d⟩
  fin_cases i <;> fin_cases j <;> simp [XuGap.ActualFiniteSU2OverlapU01.coord,
    XuGap.ActualFiniteSU2OverlapU01.advance]

theorem advance_equal (cut : Lattice N) (x : SourceSite N) (i : Fin 4) :
    siteEquiv N cut (XuGap.ActualFiniteSU2OverlapU01.advance x i) = siteEquiv N cut x + unitStep i := by
  funext j
  rw [site_apply,Pi.add_apply,advance_coord,map_add,site_apply]
  by_cases e : j=i
  · subst j
    simp [unitStep]
    abel
  · simp [unitStep,e]

end
end Step17Source.Occupied.Reindex
