import B7ActualOldPhysicalUsedCrossCompletionMarginal432
import B7ActualOldCompleteLocalPhysicalCovMeanRead432

/-! Exact raw field values across two true complete outer
samples at fixed held V (or matching copied links). The only
shared integration coordinates are the physical Used set.
Far unused standardized variables and far tree/seed choices
may differ. Same local mean and frozen/copy reads suffice.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N M:ℕ+)(L:ℕ)(r:ℝ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {S1 S2 RR:Type}[Fintype S1][Fintype S2][Fintype RR]
variable (sites1:S1→Finset (NativeSite M.val))(sites2:S2→Finset (NativeSite M.val))
variable (tree1 tree2:Link N.val→Bool)
local notation "Act1"=>ActualOldOrdinaryActiveCol432 N M L sites1 r tree1
local notation "Act2"=>ActualOldOrdinaryActiveCol432 N M L sites2 r tree2
local notation "w1"=>actualOldOrdinaryNativeWindows432 N M L sites1 r tree1
local notation "w2"=>actualOldOrdinaryNativeWindows432 N M L sites2 r tree2
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable (Sraw:Finset (Link N.val))(Zphysical:Finset Col)
variable (hActive:∀q∈actualOldPhysicalUsedOperand432 N Sraw Zphysical,
  actualActiveLink sites1 L r tree1 q.1=actualActiveLink sites2 L r tree2 q.1)
local notation "J"=> ↥(actualOldPhysicalUsedCommon432 N M L r sites1 tree1 Sraw Zphysical)
local notation "e1"=>actualOldPhysicalUsedEmbedLeft432 N M L r sites1 tree1 Sraw Zphysical
local notation "e2"=>actualOldPhysicalUsedEmbedRight432 N M L r sites1 sites2 tree1 tree2 Sraw Zphysical hActive
local notation "U1"=>actualOldComponentCoordinates432 w1 Sraw
  (Finset.univ.filter fun k:Act1=>k.val∈Zphysical)
local notation "U2"=>actualOldComponentCoordinates432 w2 Sraw
  (Finset.univ.filter fun k:Act2=>k.val∈Zphysical)
local notation "E1"=>actualOldPhysicalUsedLeftEquiv432 N M L r sites1 tree1 Sraw Zphysical
local notation "E2"=>actualOldPhysicalUsedRightEquiv432 N M L r sites1 sites2 tree1 tree2 Sraw Zphysical hActive
variable (A P:Rows Col RR)
variable (hMean:∀j:J,w1.mean A (e1 j)=w2.mean P (e2 j))
variable (g:ℝ)(z:J→ℝ)(unused1:Act1→ℝ)(unused2:Act2→ℝ)
local notation "z1"=>actualHeldCompletion U1 (z∘E1.symm) unused1
local notation "z2"=>actualHeldCompletion U2 (z∘E2.symm) unused2

theorem actualOldPhysicalCrossCompletionCoordinateRead432(e:Link N.val)(h:e∈Sraw)(c:Fin 3):
    actualHeldCoordinate w1 A g z1 (e,c)=actualHeldCoordinate w2 P g z2 (e,c):=by
  classical
  let q:Col:=(e,c)
  have ho:q∈actualOldPhysicalUsedOperand432 N Sraw Zphysical:=
    Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
  by_cases ha:actualActiveLink sites1 L r tree1 e=true
  · let j:J:=⟨q,Finset.mem_filter.mpr ⟨ho,ha⟩⟩
    have hq1:w1.loc (e1 j)=q:=rfl
    have hq2:w2.loc (e2 j)=q:=rfl
    change actualHeldCoordinate w1 A g z1 q=actualHeldCoordinate w2 P g z2 q
    rw [←hq1,actualHeldCoordinate_at, hq1,←hq2,actualHeldCoordinate_at,hMean j]
    have h1:e1 j∈U1:=(actualOldPhysicalUsedLeftRange432 N M L r sites1 tree1 Sraw Zphysical _).mp ⟨j,rfl⟩
    have h2:e2 j∈U2:=(actualOldPhysicalUsedRightRange432 N M L r sites1 sites2 tree1 tree2
      Sraw Zphysical hActive _).mp ⟨j,rfl⟩
    have he1:⟨e1 j,h1⟩=(E1 j):=Subtype.ext rfl
    have he2:⟨e2 j,h2⟩=(E2 j):=Subtype.ext rfl
    simp only [actualHeldCompletion,h1,h2,dif_pos,Function.comp_apply,he1,he2,Equiv.symm_apply_apply]
  · have ha':actualActiveLink sites2 L r tree2 e≠true:=by
      intro ht
      apply ha
      exact (hActive q ho).trans ht
    have hn1:¬∃i:Act1,w1.loc i=q:=by
      rintro ⟨i,hi⟩
      apply ha
      have he:i.val.1=e:=congrArg Prod.fst hi
      simpa [actualOldOrdinaryActiveCols432,he] using i.property
    have hn2:¬∃i:Act2,w2.loc i=q:=by
      rintro ⟨i,hi⟩
      apply ha'
      have he:i.val.1=e:=congrArg Prod.fst hi
      simpa [actualOldOrdinaryActiveCols432,he] using i.property
    simp [actualHeldCoordinate,hn1,hn2]

variable (Ubar Ubar':Config N.val)(UF UF':Config N.val)
variable (hFrozen:∀e∈Sraw,actualFrozenLink sites1 L r tree1 e=actualFrozenLink sites2 L r tree2 e)
variable (hCopy:∀e∈Sraw,actualFrozenLink sites1 L r tree1 e=false→Ubar e=Ubar' e)
variable (hUF:∀e∈Sraw,actualFrozenLink sites1 L r tree1 e=true→UF e=UF' e)

theorem actualOldPhysicalCrossCompletionRawEq432(e:Link N.val)(he:e∈Sraw):
    actualHeldNativeField w1 A g Ubar UF (actualFrozenLink sites1 L r tree1) z1 e=
      actualHeldNativeField w2 P g Ubar' UF' (actualFrozenLink sites2 L r tree2) z2 e:=by
  have hf:=hFrozen e he
  cases h0:actualFrozenLink sites1 L r tree1 e
  · simp only [actualHeldNativeField,h0,←hf,Bool.false_eq_true,if_false]
    rw [hCopy e he h0]
    congr 2
    funext c
    exact actualOldPhysicalCrossCompletionCoordinateRead432 N M L r sites1 sites2 tree1 tree2
      Sraw Zphysical hActive A P hMean g z unused1 unused2 e he c
  · simp [actualHeldNativeField,h0,←hf,hUF e he h0]

end
end Step17Source.Occupied.Marked
