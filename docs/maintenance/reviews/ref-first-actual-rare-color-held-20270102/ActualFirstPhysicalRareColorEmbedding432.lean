import Step05ActualFirstCompoundWindowsNativeReindex432
import B7ActualOldComponentExplicitUsedMarginal432

/-! The actual first active physical link rule is link-level ALL
three colors. On the exact native cut and actual Used link union,
build the rare representative link×Fin3 injection and held-color
receipt. No surjectivity assumption on an arbitrary Windows type. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset(NativeSite M.val))(cutN:Paper.Lattice N)
variable (r:ℝ)(tree:FineLink N→Bool)(radius:ℕ)(cutF:Paper.Lattice(N*2))
local notation "RawLink"=>Link (N*2).val
local notation "I"=>ActiveCol N M L sites cutN r tree
local notation "w"=>actualFirstNativeWindows432 cutF (compoundWindows N M L sites cutN r tree radius)
def actualFirstStoredFineOfNative432(e:RawLink):FineLink N:=
  (siteEquiv (N*2) cutF e.1,e.2)
local notation "p"=>actualFirstStoredFineOfNative432 N cutF
local notation "active"=>actualCompoundActiveLink N M L sites cutN r tree
local notation "frozen"=>actualCompoundFrozenLink N M L sites cutN r tree

def actualFirstNativeActiveColor432(e:RawLink)(he:active (p e)=true)(c:Fin 3):I:=
  ⟨(p e,c),by simp [compoundActiveCols,he]⟩

theorem actualFirstNativeActiveColorLoc432(e:RawLink)(he:active (p e)=true)(c:Fin 3):
    w.loc (actualFirstNativeActiveColor432 N M L sites cutN r tree cutF e he c)=(e,c):=by
  simp [actualFirstNativeActiveColor432,actualFirstNativeWindows432,
    compoundWindows,actualFirstFineNativeCol432,actualFirstStoredFineOfNative432]

theorem actualFirstNativeRegularColorAll432(e:RawLink)
    (he:e∈w.active.image Prod.fst):
    active (p e)=true ∧ ∀c:Fin 3,∃i:I,w.loc i=(e,c):=by
  classical
  obtain ⟨⟨e0,c0⟩,h0,hr⟩:=Finset.mem_image.mp he
  change e0=e at hr
  subst e0
  obtain ⟨q,hq,hqe⟩:=Finset.mem_map.mp h0
  have hqr:q=(p e,c0):=by
    apply (actualFirstFineNativeCol432 cutF).injective
    simpa [actualFirstFineNativeCol432,actualFirstStoredFineOfNative432] using hqe
  have ha:active (p e)=true:=by
    change q∈compoundActiveCols N M L sites cutN r tree at hq
    simpa [hqr,compoundActiveCols] using hq
  exact ⟨ha,fun c=>⟨actualFirstNativeActiveColor432 N M L sites cutN r tree cutF e ha c,
    actualFirstNativeActiveColorLoc432 N M L sites cutN r tree radius cutF e ha c⟩⟩

theorem actualFirstNativeActiveNotFrozen432(e:RawLink)(he:active (p e)=true):
    frozen (p e)=false:=by
  change (!tree (p e) && !frozen (p e))=true at he
  simpa only [Bool.and_eq_true_iff,Bool.not_eq_true_eq_eq_false] using (Bool.and_eq_true_iff.mp he).2

variable (Rraw:Finset RawLink)(Zreads:Finset I)
local notation "Used"=>actualOldComponentCoordinates432 w Rraw Zreads

def actualFirstNativeUsedColor432(e:RawLink)(he:active (p e)=true)
    (hr:e∈Rraw)(c:Fin 3):Used:=
  let i:=actualFirstNativeActiveColor432 N M L sites cutN r tree cutF e he c
  ⟨i,actualOldComponent_raw_mem432 w Rraw Zreads i (by
     rw [actualFirstNativeActiveColorLoc432 N M L sites cutN r tree radius cutF e he c];exact hr)⟩

/-- E is the IMAGE of actual pre-selected physical representatives,
not an occurrence roster. The original priority and branch determine E
before this injection; repeated physical links are automatically one.
Both hard halves can be members, if actually distinct representatives. -/
def actualFirstNativeRareColors432
    (E:Finset RawLink)(hRaw:E⊆Rraw)(hActive:∀e∈E,active (p e)=true):
    (E×Fin 3)↪Used where
  toFun q:=actualFirstNativeUsedColor432 N M L sites cutN r tree radius cutF Rraw Zreads
    q.1.val (hActive _ q.1.property) (hRaw q.1.property) q.2
  inj':=by
    intro a b hab
    have h:=congrArg (fun i:Used=>w.loc i.val) hab
    simp only [actualFirstNativeUsedColor432,actualFirstNativeActiveColorLoc432] at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h)

/-- H is the actual hard-argument LINK set (not full projected support
or covariance-window links). All active coordinates on H are in
Used, exactly all 3 colors, and no frozen physical link is held. -/
def actualFirstNativeHeldRegularLinks432(H:Finset RawLink):Finset RawLink:=
  H.filter (fun e=>active (p e)=true)

theorem actualFirstNativeHeldRegularReceipt432(H:Finset RawLink)(hH:H⊆Rraw)
    (e:RawLink)(he:e∈actualFirstNativeHeldRegularLinks432 N M L sites cutN r tree cutF H):
    frozen (p e)=false ∧ ∀c:Fin 3,∃i:Used,w.loc i.val=(e,c):=by
  have hr:=hH (Finset.mem_filter.mp he).1
  have ha:active (p e)=true:=(Finset.mem_filter.mp he).2
  exact ⟨actualFirstNativeActiveNotFrozen432 N M L sites cutN r tree cutF e ha,
    fun c=>⟨actualFirstNativeUsedColor432 N M L sites cutN r tree radius cutF Rraw Zreads e ha hr c,
      actualFirstNativeActiveColorLoc432 N M L sites cutN r tree radius cutF e ha c⟩⟩

end Step17Source.Occupied.Marked
