import ActualOldCompactGivenMinSameRaw432
import OriginalActualSelectedGramWindowBinding851
import OriginalActualGeneratedAffineMask851

/-! The exact original held coordinate and field definitions from ActualChronologicalPhysicalHeldChart432
are moved unchanged into the coimport-safe original actual source roster.  The compact exp body is
byte-identical to the original group formula, now imported from ActualOldFrameExpGroupCore432. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable {n:ℕ}[NeZero n]
def actualHeldCoordinate (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(z:I→ℝ)(q:Link n×Fin 3):ℝ :=
  if h:∃i,w.loc i=q then
    w.mean A (Classical.choose h)+g*z (Classical.choose h)
  else 0

def actualHeldNativeField (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(z:I→ℝ):Config n :=
  fun e=>if frozen e then UF e else
    actualFrameExpGroup (fun c=>actualHeldCoordinate w A g z (e,c))*Ubar e

def actualHeldCompletion (U:Finset I)(x:U→ℝ)(unused:I→ℝ):I→ℝ:=
  fun i=>if h:i∈U then x ⟨i,h⟩ else unused i

end Step17Source.Occupied.HardTwo
end
/-! Actual original held reconstruction on physical tree coordinates:
the original active/frozen mask excludes tree links from both.
The original registered Windows' active roster fixes the absence of
every color coordinate.  Thus the actual raw field is the copied
replica on tree links, regardless of centered used/unused values. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I Seed R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
theorem actualOldNativeTreeNotFrozenSameRoot432
    (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(tree:Link n→Bool)(e:Link n)
    (ht:tree e=true):actualFrozenLink sites L r tree e=false:=by
  classical
  unfold actualFrozenLink
  simp [ht]

theorem actualOldNativeHeldTreeReadsCopySameRoot432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(tree:Link n→Bool)
    (g:ℝ)(Ubar UF:Config n)(z:I→ℝ)
    (hRoster:w.active=(Finset.univ.filter fun q=>actualActiveLink sites L r tree q.1=true))
    (e:Link n)(ht:tree e=true):
    actualHeldNativeField w A g Ubar UF (actualFrozenLink sites L r tree) z e=Ubar e:=by
  classical
  rw [actualHeldNativeField,if_neg (by simp [actualOldNativeTreeNotFrozenSameRoot432 sites L r tree e ht])]
  have hc:(fun c:Fin 3=>actualHeldCoordinate w A g z (e,c))=0:=by
    funext c
    unfold actualHeldCoordinate
    have hn:¬∃i,w.loc i=(e,c):=by
      rintro ⟨i,hi⟩
      have hl:=w.live i
      rw [hRoster,hi] at hl
      have ha:actualActiveLink sites L r tree e=true:=(Finset.mem_filter.mp hl).2
      simp [actualActiveLink,ht] at ha
    rw [dif_neg hn]
    rfl
  rw [hc,actualOldFrameExpGroupZero432,one_mul]

theorem actualOldNativeHeldTreeReadsOneSameRoot432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(tree:Link n→Bool)
    (g:ℝ)(Ubar UF:Config n)(z:I→ℝ)
    (hRoster:w.active=(Finset.univ.filter fun q=>actualActiveLink sites L r tree q.1=true))
    (hCopy:∀e,tree e=true→Ubar e=1):
    ∀e,tree e=true→actualHeldNativeField w A g Ubar UF
      (actualFrozenLink sites L r tree) z e=1:=by
  intro e he
  exact (actualOldNativeHeldTreeReadsCopySameRoot432 w A sites L r tree g Ubar UF z hRoster e he).trans (hCopy e he)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeNotFrozenSameRoot432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldTreeReadsCopySameRoot432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldTreeReadsOneSameRoot432
