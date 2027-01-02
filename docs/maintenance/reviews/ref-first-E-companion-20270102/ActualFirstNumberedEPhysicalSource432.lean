import ActualFirstNumberedECompanion432

/-! Direct same held actual grouped E key, not an external
scalar callback. Complete raw reads union with inherited
proof/selector/repair/negative queries before remote/Used.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open scoped Classical BigOperators
variable {N:ℕ+}{I R A0:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (cutN:Paper.Lattice N)(row:ActualOrdinaryRowConstants)(topMID:ActualFlagshipWilsonTopFamily432)
variable (ζ:ℂ){t:ℝ}(keep:Finset A0)(data:A0→ActualFirstMixedRegularEEntry432 N t)
local notation "E" => ActualFirstRegularEPhysicalKey432 N
variable (mult:E→ℕ)
local notation "Copy" => Σe:E,Fin(mult e)
variable (extraRead:Copy→Finset (Link (N*2).val))

def actualFirstNumberedEFullRaw432(c:Copy):Finset (Link (N*2).val):=
  actualFirstRegularEGroupedReads432 N keep data c.1∪extraRead c

def actualFirstNumberedEGrouped432(z:A.used→ℝ)(k:E):ℂ:=
  actualFirstRegularEGroupedValue432 N A.cut cutN row topMID ζ
    (A.rawNative z) keep data k

/-- Membership order is supplied by original actual physical
gate argument list, not coefficient value. Full physical
regular read set exactly matches hard/int. -/
variable (ordered:Copy→List (ActualFirstRareUsedLink432 A))
variable (remote:Copy→Bool)
variable (χhard χint χquiet:ℝ→ℝ)(Rhard Rint R0:ℝ)
variable (choice:∀c:Copy,ActualFirstEVariant432 mult ordered c)

def actualFirstNumberedEPhysicalValue432(z:A.used→ℝ)(c:Copy):ℂ:=
  actualFirstEVariantValue432 A mult ordered remote
    (actualFirstNumberedEGrouped432 A cutN row topMID ζ keep data)
    χhard χint χquiet Rhard Rint R0 c (choice c) z

end Step17Source.Occupied.Marked
