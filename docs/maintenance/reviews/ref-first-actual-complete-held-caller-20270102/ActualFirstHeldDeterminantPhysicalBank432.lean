import ActualCompoundSelectedRowsWindows432
import ActualFirstWindowDeterminantNumericalRole432

/-! Source candidate for missing held physical bank alias. Exactly
selected full identity-completed Gram and empty-seed same-tag
flat reference, all physical midpoint windows and one physical
link/color localPair negative-log read. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.Sprint19 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace(N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X0" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable {Seed H Z:Type}[Fintype Seed][Fintype H]

structure ActualFirstHeldDeterminantInputs432 where
  sites:Seed→Finset(NativeSite M.val)
  cutN:Paper.Lattice N
  r:ℝ
  radius:ℕ
  tree:FineLink N→Bool
  rawFrozen:Z→FineCol N→ℝ
  X:Z→H→X0
  w:H→ℝ
  dF:Z→H→F→Fin 3→FineCol N→ℝ
  dQ:Z→H→B→Fin 3→FineCol N→ℝ
  potentialF:H→F→Finset(FineLink N)
  potentialB:H→B→Finset(FineLink N)
  Xhat:H→X0
  dF0:H→F→Fin 3→FineCol N→ℝ
  dQ0:H→B→Fin 3→FineCol N→ℝ
  potentialF0:H→F→Finset(FineLink N)
  potentialB0:H→B→Finset(FineLink N)

def actualFirstEmptySeeds432 (M:ℕ+):Empty→Finset(NativeSite M.val):=fun e=>nomatch e

variable (L:ℕ)(D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z))

def actualFirstHeldSelectedDetRows432(z:Z):Rows (FineCol N) (AffineSlot F B H):=
  compoundSelectedRows N M L D.sites D.cutN D.r D.tree (D.rawFrozen z) (D.X z) D.w (D.dF z) (D.dQ z)
    (fun h=>actualCompoundSelectedRow N M L D.sites D.cutN D.r D.tree (D.potentialF h))
    (fun h=>actualCompoundSelectedRow N M L D.sites D.cutN D.r D.tree (D.potentialB h))

def actualFirstHeldSelectedDetGram432(z:Z):Matrix (FineCol N) (FineCol N) ℝ:=
  fullSelectedGram (compoundWindows N M L D.sites D.cutN D.r D.tree D.radius)
    (actualFirstHeldSelectedDetRows432 N M L D z)

def actualFirstHeldReferenceDetRows432:Rows (FineCol N) (AffineSlot F B H):=
  compoundSelectedRows N M L (actualFirstEmptySeeds432 M) D.cutN D.r D.tree (fun _=>0)
    D.Xhat D.w D.dF0 D.dQ0
    (fun h=>actualCompoundSelectedRow N M L (actualFirstEmptySeeds432 M) D.cutN D.r D.tree (D.potentialF0 h))
    (fun h=>actualCompoundSelectedRow N M L (actualFirstEmptySeeds432 M) D.cutN D.r D.tree (D.potentialB0 h))

def actualFirstHeldReferenceDetGram432:Matrix (FineCol N) (FineCol N) ℝ:=
  fullSelectedGram (compoundWindows N M L (actualFirstEmptySeeds432 M) D.cutN D.r D.tree D.radius)
    (actualFirstHeldReferenceDetRows432 N M L D)

/-- Exactly one local full-color block negative log or one resolved
ordered scalar tail word. No additional frozen normalization here. -/
def actualFirstHeldDeterminantValue432 (z:Z) :
    ActualFirstPhysicalDeterminantLabel432 (FineLink N)→ℝ:=
  actualFirstPhysicalDeterminantNegativeLog432
    (actualFirstHeldSelectedDetGram432 N M L D z)
    (actualFirstHeldReferenceDetGram432 N M L D)
    (compoundFullWindowRoster N D.radius) (compoundFullWindowRoster N D.radius)

end Step17Source.Occupied.HardTwo
