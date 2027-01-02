import ActualFirstPhysicalRareColorEmbedding432
import Step05ActualPrimaryRareOrderedVariantReentry432

/-! Actual ordered rare occurrence positions and the IMAGE of their
true physical stored links on the SAME local Used coordinate set.
No global full color embedding for unused/nonregular links. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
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
local notation "p"=>actualFirstStoredFineOfNative432 N cutF
local notation "active"=>actualCompoundActiveLink N M L sites cutN r tree
variable (Rraw:Finset RawLink)(Zreads:Finset I)
local notation "Used"=>actualOldComponentCoordinates432 w Rraw Zreads
variable {O:Type}[DecidableEq O]
variable (selected:Finset O)(read:O→List RawLink)(pos:∀o,Fin (read o).length)
local notation "rep"=>fun o=>(read o).get (pos o)
local notation "E"=>selected.image rep
variable (hRead:∀o∈selected,∀e∈read o,e∈Rraw∧active (p e)=true)

def actualFirstSelectedPhysicalRareColor432:(E×Fin 3)↪Used :=
  actualFirstNativeRareColors432 N M L sites cutN r tree radius cutF Rraw Zreads E
    (by intro e he;obtain ⟨o,ho,rfl⟩:=Finset.mem_image.mp he
        exact (hRead o ho _ (List.get_mem (read o) (pos o))).1)
    (by intro e he;obtain ⟨o,ho,rfl⟩:=Finset.mem_image.mp he
        exact (hRead o ho _ (List.get_mem (read o) (pos o))).2)

local notation "inj"=>actualFirstSelectedPhysicalRareColor432 N M L sites cutN r tree radius cutF
  Rraw Zreads selected read pos hRead
variable (χ:O→RawLink→(Used→ℝ)→ℂ)(z:Used→ℝ)(R0:ℝ)

theorem actualFirstSelectedRareVariantProductZero432
    (hplateau:∀o (ho:o∈selected),
      (∑c:Fin 3,(z (inj (⟨rep o,Finset.mem_image.mpr ⟨o,ho,rfl⟩⟩,c)))^2)<R0^2→χ o (rep o) z=1)
    (hfail:¬∀e:E,R0^2≤∑c:Fin 3,(z (inj (e,c)))^2):
    (∏ o∈selected,actualPrimaryRareAt432 (χ o) z (read o) (pos o))=0:=by
  classical
  push_neg at hfail
  obtain ⟨e,he⟩:=hfail
  obtain ⟨o,ho,hrep⟩:=Finset.mem_image.mp e.property
  have heq:e=⟨rep o,Finset.mem_image.mpr ⟨o,ho,rfl⟩⟩:=Subtype.ext hrep.symm
  rw [heq] at he
  exact Finset.prod_eq_zero ho
    (actualPrimaryRareAt_zero_of_plateau432 (χ o) z (read o) (pos o) (hplateau o ho he))

end Step17Source.Occupied.Marked
