import ActualFirstStartupFinalRegularE432
import ActualFirstPhysicalRareColorEmbedding432
import B7ActualOldWholeSiteCompleteFreezeRemote432

/-! Original 600r remote test on actual first hard2+soft
compound parents, every incident raw nonTree/frozen query
and nested 10r seed reads. No ordinary fine stride alias. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.Sprint19
open scoped Classical BigOperators
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed Copy:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
variable (tree:FineLink N→Bool)
local notation "Y" => NativeSite M.val
local notation "Raw" => Link (N*2).val
local notation "p" => actualFirstStoredFineOfNative432 N cutF
local notation "parent" => compoundNativeParent N M L cutN
local notation "frozen" => actualCompoundFrozenLink N M L sites cutN r tree
local notation "active" => actualCompoundActiveLink N M L sites cutN r tree
variable (FullRaw:Copy→Finset Raw)
variable (stencil rectangle:Copy→Finset Y)(short:Copy→Bool)

def actualFirstEFullNonTree432(c:Copy):Finset Raw:=
  (FullRaw c).filter fun e=>tree (p e)=false

def actualFirstEFullRegular432(c:Copy):Finset Raw:=
  (FullRaw c).filter fun e=>active (p e)=true

def actualFirstERemoteCore432(c:Copy):Finset Y:=
  stencil c∪(if short c then rectangle c else ∅)∪
    ((actualFirstEFullNonTree432 N cutF tree FullRaw c).image fun e=>parent (p e).1)∪
    ((actualFirstEFullNonTree432 N cutF tree FullRaw c).image fun e=>parent ((p e).1+Paper.unitStep (p e).2))

def actualFirstERemote600432(c:Copy):Finset Y:=
  Finset.univ.filter (fun x=>∃y∈actualFirstERemoteCore432 N M L cutF cutN tree FullRaw stencil rectangle short c,
    dist x y≤600*r)

def actualFirstERemoteFreezeLinks432(c:Copy):Finset Raw:=
  Finset.univ.filter fun e=>parent (p e).1∈actualFirstERemote600432 N M L cutF cutN r tree FullRaw stencil rectangle short c ∨
    parent ((p e).1+Paper.unitStep (p e).2)∈actualFirstERemote600432 N M L cutF cutN r tree FullRaw stencil rectangle short c

def actualFirstERemoteFreezeSeedQueries432(e:Raw):Finset Y:=
  Finset.univ.filter fun y=>dist (parent (p e).1) y≤10*r ∨
    dist (parent ((p e).1+Paper.unitStep (p e).2)) y≤10*r

def actualFirstECompleteRemoteQueries432(c:Copy):Finset Y:=
  actualFirstERemote600432 N M L cutF cutN r tree FullRaw stencil rectangle short c∪
    (actualFirstERemoteFreezeLinks432 N M L cutF cutN r tree FullRaw stencil rectangle short c).biUnion
      (actualFirstERemoteFreezeSeedQueries432 N M L cutF cutN r)

def actualFirstECompleteRemote432(c:Copy):Bool:=
  decide (Disjoint (actualFirstERemote600432 N M L cutF cutN r tree FullRaw stencil rectangle short c)
    (Finset.univ.biUnion sites) ∧
    ∀e∈actualFirstERemoteFreezeLinks432 N M L cutF cutN r tree FullRaw stencil rectangle short c,
      frozen (p e)=false)

theorem actualFirstECompleteRemoteFailed432(c:Copy)
    (h:actualFirstECompleteRemote432 N M L cutF cutN sites r tree FullRaw stencil rectangle short c=false):
    ∃s:Seed,∃y∈sites s,y∈actualFirstECompleteRemoteQueries432 N M L cutF cutN r tree FullRaw stencil rectangle short c:=by
  by_contra hn
  have hh:actualFirstECompleteRemote432 N M L cutF cutN sites r tree FullRaw stencil rectangle short c=true:=by
    apply decide_eq_true
    constructor
    · rw [Finset.disjoint_left]
      intro y hy hs
      obtain ⟨s,_,hys⟩:=Finset.mem_biUnion.mp hs
      exact hn ⟨s,y,hys,Finset.mem_union_left _ hy⟩
    · intro e he
      cases hf:frozen (p e)
      · rfl
      · have hf':tree (p e)=false∧∃s:Seed,∃y∈sites s,
          dist (parent (p e).1) y≤10*r ∨
          dist (parent ((p e).1+Paper.unitStep (p e).2)) y≤10*r:=by
            simpa only [actualCompoundFrozenLink,decide_eq_true_eq] using hf
        obtain ⟨s,y,hy,hd⟩:=hf'.2
        exact (hn ⟨s,y,hy,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨e,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩)⟩).elim
  rw [h] at hh
  contradiction

theorem actualFirstERemoteRegularEqNonTree432(c:Copy)(hr:0≤r)
    (h:actualFirstECompleteRemote432 N M L cutF cutN sites r tree FullRaw stencil rectangle short c=true):
    actualFirstEFullRegular432 N M L cutF cutN sites r tree FullRaw c=
      actualFirstEFullNonTree432 N cutF tree FullRaw c:=by
  ext e
  constructor
  · intro he
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨ha,by simpa [actualCompoundActiveLink] using (Bool.and_eq_true_iff.mp hb).1⟩
  · intro he
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp he
    have htest:e∈actualFirstERemoteFreezeLinks432 N M L cutF cutN r tree FullRaw stencil rectangle short c:=by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Or.inl ?_⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,parent (p e).1,?_,?_⟩
      · unfold actualFirstERemoteCore432
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩))
      · rw [dist_self];linarith
    have hf: frozen (p e)=false:=(of_decide_eq_true h).2 e htest
    exact Finset.mem_filter.mpr ⟨ha,by simp [actualCompoundActiveLink,hb,hf]⟩

end Step17Source.Occupied.Marked
