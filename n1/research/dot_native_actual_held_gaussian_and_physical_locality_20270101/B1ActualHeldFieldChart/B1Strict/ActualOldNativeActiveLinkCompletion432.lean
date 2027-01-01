import ActualOldNativeActiveRelativeHeldRead432
/-! Literal active physical link completion at fixed actual frozen
field and copied replica. Same original selected held field after
the exact affine Pauli chart. No gauge tree measure change assumed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.Sprint19
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable (N M:ℕ+)(L:ℕ)
local instance b1ActCompletionN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ActCompletionM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1ActCompletionMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R](sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local notation "Jact"=>NativeActiveLinkSlot432 N M L sites r tree
local instance b1ActCompletionEq : DecidableEq Iact:=Classical.decEq _
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M L sites r tree
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
def actualOldNativeActiveLinkCompletion432(Ubar UF:Config N.val)(Uact:Jact→SU2):Config N.val:=
  fun e=>if h:e∈actualOldNativeActiveLinks432 N M L sites r tree then Uact ⟨e,h⟩
    else if actualFrozenLink sites L r tree e then UF e else Ubar e
theorem actualOldNativeActiveLinkCompletionMeasurable432(Ubar UF:Config N.val):
    Measurable (actualOldNativeActiveLinkCompletion432 N M L sites r tree Ubar UF):=by
  apply measurable_pi_iff.mpr
  intro e
  unfold actualOldNativeActiveLinkCompletion432
  split
  · exact measurable_pi_apply _
  · exact measurable_const
theorem actualOldNativeActiveLinkCompletionHeld432
    (Ubar UF:Config N.val)(A:Rows (Link N.val×Fin 3) R)(g:ℝ)(z:Iact→ℝ):
    actualOldNativeActiveLinkCompletion432 N M L sites r tree Ubar UF
      (actualOldNativeRelativeProductExp432 (fun q:Jact=>Ubar q.val)
        (curryAct ((Win).mean A+g•z)))=
    actualHeldNativeField Win A g Ubar UF (actualFrozenLink sites L r tree) z:=by
  classical
  funext e
  unfold actualOldNativeActiveLinkCompletion432
  by_cases h:e∈actualOldNativeActiveLinks432 N M L sites r tree
  · rw [dif_pos h]
    exact (actualOldNativeActiveRelativeHeldRead432 N M L sites r tree A g z Ubar UF ⟨e,h⟩).symm
  rw [dif_neg h,actualHeldNativeField]
  by_cases hf:actualFrozenLink sites L r tree e=true
  · simp [hf]
  · have hf0:actualFrozenLink sites L r tree e=false:=Bool.eq_false_of_not_eq_true hf
    rw [if_neg (by simp [hf0]),if_neg (by simp [hf0])]
    have hc:(fun c:Fin 3=>actualHeldCoordinate Win A g z (e,c))=0:=by
      funext c
      unfold actualHeldCoordinate
      have hn:¬∃i,(Win).loc i=(e,c):=by
        rintro ⟨i,hi⟩
        have hl: (Win).loc i∈(Win).active:=(Win).live i
        rw [hi] at hl
        have ha:actualActiveLink sites L r tree e=true:=(Finset.mem_filter.mp hl).2
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
      rw [dif_neg hn]
      rfl
    rw [hc,actualOldFrameExpGroupZero432,one_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveLinkCompletionHeld432
