import ActualFirstCompleteRemoteEGeometry432
import ActualFirstUsedRareOptionalVariant432
import ActualFirstHeldOldSelectedFactor432

/-! Actual first numbered E on the same grouped startup coefficient.
Remote raw=principal+companion linearly; ordered rare positions
refine the companion only. One original E factorial. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped Classical BigOperators
variable {N:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable {E:Type}(mult:E→ℕ)
local notation "Copy" => Σe:E,Fin(mult e)
local notation "Z" => A.used→ℝ
variable (read:Copy→List (ActualFirstRareUsedLink432 A))
variable (remote:Copy→Bool)
variable (rawE:Z→E→ℂ)
variable (χhard χint χquiet:ℝ→ℝ)(Rhard Rint R0:ℝ)

/-- Literal mean+gZ hard radius, distinct from centered int. -/
def actualFirstEHeldRadius432(z:Z)(e:ActualFirstRareUsedLink432 A):ℝ:=
  Real.sqrt (∑c:Fin 3,(actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
    (actualHeldCompletion A.used z A.unused) (e.val,c))^2)

def actualFirstEHard432(c:Copy)(z:Z):ℝ:=
  (read c).toFinset.prod
    (fun e=>smallProfile χhard Rhard (actualFirstEHeldRadius432 A z e))

def actualFirstEInt432(c:Copy)(z:Z):ℝ:=
  (read c).toFinset.prod
    (fun e=>smallProfile χint Rint (actualFirstRareCenteredRadius432 A z e))

/-- Physical rawE is already the actual full grouped E on
its final good-support indicator, zero otherwise. This
avoids evaluating any unmasked extension on bad inputs. -/
def actualFirstERaw432(c:Copy)(z:Z):ℂ:=
  let hard:=actualFirstEHard432 A mult read χhard Rhard c z
  if hard=0 then 0 else (hard:ℂ)*rawE z c.1

def actualFirstEPrincipal432(c:Copy)(z:Z):ℂ:=
  let q:=actualFirstEInt432 A mult read χint Rint c z
  if q=0 then 0 else (q:ℂ)*actualFirstERaw432 A mult read rawE χhard Rhard c z

def actualFirstECompanion432(c:Copy)(z:Z):ℂ:=
  actualFirstERaw432 A mult read rawE χhard Rhard c z-
    actualFirstEPrincipal432 A mult read rawE χhard χint Rhard Rint c z

theorem actualFirstERemoteSplit432(c:Copy)(z:Z):
    actualFirstEPrincipal432 A mult read rawE χhard χint Rhard Rint c z+
    actualFirstECompanion432 A mult read rawE χhard χint Rhard Rint c z=
    actualFirstERaw432 A mult read rawE χhard Rhard c z:=by
  unfold actualFirstECompanion432
  ring

/-- Use a *smaller* quiet support lying inside entire int
plateau. Hard/int factors at the same canonical physical
link are each one original factor; rare positions retain
the ordered representative list, including repeats. -/
theorem actualFirstECompanionQuietZero432(c:Copy)(z:Z)
    (hR:0<R0)(hI:0<Rint)(hsmall:2*R0≤Rint)
    (hχq:∀u,4≤u→χquiet u=0)
    (hχi:∀u,0≤u→u≤1→χint u=1):
    actualFirstECompanion432 A mult read rawE χhard χint Rhard Rint c z=0∨
      ((read c).map (fun e=>actualFirstRareQuiet432 A χquiet R0 e z)).prod=0:=by
  by_cases hn:((read c).map (fun e=>actualFirstRareQuiet432 A χquiet R0 e z)).prod=0
  · exact Or.inr hn
  · apply Or.inl
    have hi:actualFirstEInt432 A mult read χint Rint c z=1:=by
      unfold actualFirstEInt432
      apply Finset.prod_eq_one
      intro e he
      have hem:e∈read c:=by simpa using he
      have hq:actualFirstRareQuiet432 A χquiet R0 e z≠0:=by
        intro hz
        apply hn
        exact List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨e,hem,hz⟩)
      exact actualFirstPrSmallProfileOne432 χint Rint _ hI
        (Real.sqrt_nonneg _) ((actualFirstRareQuietNonzeroSmall432 A χquiet R0 e z hR hχq hq).le.trans hsmall) hχi
    simp [actualFirstECompanion432,actualFirstEPrincipal432,hi]

/-- Exactly one variant per numbered original E copy.
The rare companion label has an original physical position. -/
inductive ActualFirstEVariant432(c:Copy) where
  | raw
  | principal
  | companion (position:Fin (read c).length)

def actualFirstEVariantValue432(c:Copy)(v:ActualFirstEVariant432 mult read c)(z:Z):ℂ:=
  match v with
  | .raw=>if remote c then 0 else actualFirstERaw432 A mult read rawE χhard Rhard c z
  | .principal=>if remote c then actualFirstEPrincipal432 A mult read rawE χhard χint Rhard Rint c z else 0
  | .companion i=>if remote c then
      actualFirstECompanion432 A mult read rawE χhard χint Rhard Rint c z*
        actualPrimaryRareAt432 (actualFirstRareQuiet432 A χquiet R0) z (read c) i
    else 0

def actualFirstEVariantRepresentative432(c:Copy)(v:ActualFirstEVariant432 mult read c):
    Option (ActualFirstRareUsedLink432 A):=
  match v with
  | .companion i=>some ((read c).get i)
  | _=>none

end Step17Source.Occupied.Marked
