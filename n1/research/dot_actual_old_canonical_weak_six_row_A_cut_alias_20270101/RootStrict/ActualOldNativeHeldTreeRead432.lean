import ActualChronologicalPhysicalHeldChart432
import OriginalActualGeneratedAffineMask851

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
theorem actualOldNativeHeldExpZero432:actualFrameExpGroup 0=(1:SU2):=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup 0)=(1:Mat2)
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat]
  have hc:actualFrameCosSeries 0=1:=by simpa using actualFrameCosSquareEval 0
  simp only [Pi.zero_apply,zero_pow (by decide:2≠0),Finset.sum_const_zero,mul_zero,hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat,Matrix.one_apply]
theorem actualOldNativeTreeNotFrozen432
    (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(tree:Link n→Bool)(e:Link n)
    (ht:tree e=true):actualFrozenLink sites L r tree e=false:=by
  classical
  unfold actualFrozenLink
  simp [ht]

theorem actualOldNativeHeldTreeReadsCopy432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(tree:Link n→Bool)
    (g:ℝ)(Ubar UF:Config n)(z:I→ℝ)
    (hRoster:w.active=(Finset.univ.filter fun q=>actualActiveLink sites L r tree q.1=true))
    (e:Link n)(ht:tree e=true):
    actualHeldNativeField w A g Ubar UF (actualFrozenLink sites L r tree) z e=Ubar e:=by
  classical
  rw [actualHeldNativeField,if_neg (by simp [actualOldNativeTreeNotFrozen432 sites L r tree e ht])]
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
  rw [hc,actualOldNativeHeldExpZero432,one_mul]

theorem actualOldNativeHeldTreeReadsOne432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)(tree:Link n→Bool)
    (g:ℝ)(Ubar UF:Config n)(z:I→ℝ)
    (hRoster:w.active=(Finset.univ.filter fun q=>actualActiveLink sites L r tree q.1=true))
    (hCopy:∀e,tree e=true→Ubar e=1):
    ∀e,tree e=true→actualHeldNativeField w A g Ubar UF
      (actualFrozenLink sites L r tree) z e=1:=by
  intro e he
  exact (actualOldNativeHeldTreeReadsCopy432 w A sites L r tree g Ubar UF z hRoster e he).trans (hCopy e he)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeNotFrozen432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldTreeReadsCopy432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldTreeReadsOne432
