import ActualOldNativeActiveHaarScaledIntegral432
import ActualOldNativeHeldTreeOneUnified432
/-! Actual active-coordinate affine Haar chart reads the SAME
original held field, including the selected actual Win.mean.
Fixed frozen/tree links are not reparameterized here. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.Sprint19
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable (N M:ℕ+)(L:ℕ)
local instance b1ActHeldReadN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ActHeldReadM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1ActHeldReadMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R](sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local notation "Jact"=>NativeActiveLinkSlot432 N M L sites r tree
local instance b1ActHeldReadEq : DecidableEq Iact:=Classical.decEq _
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M L sites r tree
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
variable (A:Rows (Link N.val×Fin 3) R)(g:ℝ)
theorem actualOldNativeActiveRelativeHeldCoordinate432
    (z:ActualOldOrdinaryActiveCol432 N M L sites r tree→ℝ) (e:Jact)(c:Fin 3):
    actualHeldCoordinate Win A g z (e.val,c)=
      curryAct ((Win).mean A+g•z) e c:=by
  classical
  let i:Iact:=(actualOldNativeActiveColorEquiv432 N M L sites r tree).symm (e,c)
  have hi:(Win).loc i=(e.val,c):=rfl
  have hh:∃j,(Win).loc j=(e.val,c):=⟨i,hi⟩
  unfold actualHeldCoordinate
  rw [dif_pos hh]
  have hj:Classical.choose hh=i:=(Win).loc.injective ((Classical.choose_spec hh).trans hi.symm)
  rw [hj]
  rfl
theorem actualOldNativeActiveRelativeHeldRead432
    (z:ActualOldOrdinaryActiveCol432 N M L sites r tree→ℝ)(Ubar UF:Config N.val)(e:Jact):
    actualHeldNativeField Win A g Ubar UF (actualFrozenLink sites L r tree) z e.val=
      actualOldNativeRelativeProductExp432 (fun q:Jact=>Ubar q.val) (curryAct ((Win).mean A+g•z)) e:=by
  have ha:actualActiveLink sites L r tree e.val=true:=(Finset.mem_filter.mp e.property).2
  have hf:actualFrozenLink sites L r tree e.val=false:=by
    unfold actualActiveLink at ha
    cases h:actualFrozenLink sites L r tree e.val <;> simp_all
  unfold actualHeldNativeField actualOldNativeRelativeProductExp432
  rw [if_neg (by simp [hf])]
  have hc:(fun c:Fin 3=>actualHeldCoordinate Win A g z (e.val,c))=
      curryAct ((Win).mean A+g•z) e:=funext
        (fun c=>actualOldNativeActiveRelativeHeldCoordinate432 N M L sites r tree A g z e c)
  rw [hc]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveRelativeHeldCoordinate432
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveRelativeHeldRead432
