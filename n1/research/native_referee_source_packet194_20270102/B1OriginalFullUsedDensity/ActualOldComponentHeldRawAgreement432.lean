import ActualOldFrameExpGroupCore432
import ActualOldComponentUsedCoordinateUnion432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {I G R:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]
variable {n:ℕ}[NeZero n]
def actualHeldCoordinate (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(z:I→ℝ)(q:Link n×Fin 3):ℝ :=
  if h:∃i,w.loc i=q then
    w.mean A (Classical.choose h)+g*z (Classical.choose h)
  else 0

theorem actualHeldCoordinate_at (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(z:I→ℝ)(i:I):
    actualHeldCoordinate w A g z (w.loc i)=w.mean A i+g*z i:=by
  unfold actualHeldCoordinate
  have h:∃j,w.loc j=w.loc i:=⟨i,rfl⟩
  rw [dif_pos h]
  have e:Classical.choose h=i:=w.loc.injective (Classical.choose_spec h)
  rw [e]

/-- Exact original selected physical reconstruction. Frozen positions
are literal held group arguments, tree coordinates fixed by copied Ubar.
The group exponential is the entire real SU2 source already proved.
No chart protector is inferred just from this globally defined value. -/
def actualHeldNativeField (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(z:I→ℝ):Config n :=
  fun e=>if frozen e then UF e else
    actualFrameExpGroup (fun c=>actualHeldCoordinate w A g z (e,c))*Ubar e

theorem actualHeldNativeField_frozen (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(z:I→ℝ)(e:Link n)
    (he:frozen e=true):
    actualHeldNativeField w A g Ubar UF frozen z e=UF e:=by
  simp [actualHeldNativeField,he]

/-- A literal full physical read e depends only on its ACTUAL active
colors; omitted inactive colors are fixed zero, never independently
resampled. Two arbitrary unused-coordinate completions therefore
give the same numerical matrix on that physical link. -/
theorem actualHeldNativeField_local (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(z z':I→ℝ)(e:Link n)
    (he:∀i:I,(w.loc i).1=e→z i=z' i):
    actualHeldNativeField w A g Ubar UF frozen z e=
      actualHeldNativeField w A g Ubar UF frozen z' e:=by
  unfold actualHeldNativeField
  split
  · rfl
  · congr 2
    funext c
    unfold actualHeldCoordinate
    split
    · rename_i h
      rw [he (Classical.choose h) (congrArg Prod.fst (Classical.choose_spec h))]
    · rfl

/-- The used Z chart is literal restriction of full active variables.
Extend by ANY fixed values outside its actual U; all local reads whose
active colors belong to U coincide with the complete global chart. -/
def actualHeldCompletion (U:Finset I)(x:U→ℝ)(unused:I→ℝ):I→ℝ:=
  fun i=>if h:i∈U then x ⟨i,h⟩ else unused i

theorem actualHeldCompletion_same (U:Finset I)(x:U→ℝ)(u v:I→ℝ)(i:I)(hi:i∈U):
    actualHeldCompletion U x u i=actualHeldCompletion U x v i:=by
  simp [actualHeldCompletion,hi]

theorem actualHeldNativeField_used (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(U:Finset I)(x:U→ℝ)(u v:I→ℝ)(e:Link n)
    (he:∀i:I,(w.loc i).1=e→i∈U):
    actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion U x u) e=
      actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion U x v) e:=
  actualHeldNativeField_local w A g Ubar UF frozen _ _ e
    (fun i hi=>actualHeldCompletion_same U x u v i (he i hi))

end Step17Source.Occupied.HardTwo
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory
variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
theorem actualOldComponentRawAgreement432
    (w : Windows I (Link n × Fin 3)) (A : Rows (Link n × Fin 3) R)
    (g : ℝ) (Ubar UF : Config n) (frozen : Link n → Bool)
    (Sraw : Finset (Link n)) (Zreads : Finset I)
    (z : actualOldComponentCoordinates432 w Sraw Zreads → ℝ)
    (u v : I → ℝ) (e : Link n) (he : e ∈ Sraw) :
    actualHeldNativeField w A g Ubar UF frozen
        (actualHeldCompletion (actualOldComponentCoordinates432 w Sraw Zreads) z u) e =
      actualHeldNativeField w A g Ubar UF frozen
        (actualHeldCompletion (actualOldComponentCoordinates432 w Sraw Zreads) z v) e := by
  apply actualHeldNativeField_used
  intro i hi
  apply actualOldComponent_raw_mem432 w Sraw Zreads i
  rw [hi]
  exact he
theorem actualOldComponentFullRawAgreement432
    (w : Windows I (Link n × Fin 3)) (A : Rows (Link n × Fin 3) R)
    (g : ℝ) (Ubar UF : Config n) (frozen : Link n → Bool)
    (Sraw : Finset (Link n)) (Zreads : Finset I)
    (z:I→ℝ)(u:I→ℝ)(e:Link n)(he:e∈Sraw):
    actualHeldNativeField w A g Ubar UF frozen z e=
      actualHeldNativeField w A g Ubar UF frozen
        (actualHeldCompletion (actualOldComponentCoordinates432 w Sraw Zreads) (fun i=>z i.val) u) e:=by
  apply actualHeldNativeField_local
  intro i hi
  have hm: i∈actualOldComponentCoordinates432 w Sraw Zreads:=
    actualOldComponent_raw_mem432 w Sraw Zreads i (by rwa [hi])
  simp [actualHeldCompletion,hm]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.HardTwo.actualHeldCoordinate_at
#print axioms Step17Source.Occupied.HardTwo.actualHeldNativeField_local
#print axioms Step17Source.Occupied.HardTwo.actualHeldNativeField_used
#print axioms Step17Source.Occupied.Marked.actualOldComponentRawAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldComponentFullRawAgreement432
