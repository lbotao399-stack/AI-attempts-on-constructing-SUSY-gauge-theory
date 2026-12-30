import OriginalActualNativeFlatPatchGap851

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativeAxialWitnessGenerator851
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
open scoped BigOperators
variable {n : ℕ} [NeZero n]

/-- Actual base-relative lifted nonnegative coordinate (may cross the
period seam in the original stored coordinate). -/
def offsets (base x : Site n) : Fin 4→ℕ :=
  ![(x.1-base.1).val,(x.2.1-base.2.1).val,
    (x.2.2.1-base.2.2.1).val,(x.2.2.2-base.2.2.2).val]

theorem endRun0 (x : Site n) (k : ℕ) :
    pathEnd x (List.replicate k 0)=(x.1+(k:Fin n),x.2.1,x.2.2.1,x.2.2.2) := by
  induction k generalizing x with
  | zero => simp [pathEnd]
  | succ k ih =>
    simp only [List.replicate_succ,pathEnd,Nat.cast_succ]
    rw [ih]
    simp [advance,add_assoc,add_comm,add_left_comm]
theorem endRun1 (x : Site n) (k : ℕ) :
    pathEnd x (List.replicate k 1)=(x.1,x.2.1+(k:Fin n),x.2.2.1,x.2.2.2) := by
  induction k generalizing x with
  | zero => simp [pathEnd]
  | succ k ih =>
    simp only [List.replicate_succ,pathEnd,Nat.cast_succ]
    rw [ih]
    simp [advance,add_assoc,add_comm,add_left_comm]
theorem endRun2 (x : Site n) (k : ℕ) :
    pathEnd x (List.replicate k 2)=(x.1,x.2.1,x.2.2.1+(k:Fin n),x.2.2.2) := by
  induction k generalizing x with
  | zero => simp [pathEnd]
  | succ k ih =>
    simp only [List.replicate_succ,pathEnd,Nat.cast_succ]
    rw [ih]
    simp [advance,add_assoc,add_comm,add_left_comm]
theorem endRun3 (x : Site n) (k : ℕ) :
    pathEnd x (List.replicate k 3)=(x.1,x.2.1,x.2.2.1,x.2.2.2+(k:Fin n)) := by
  induction k generalizing x with
  | zero => simp [pathEnd]
  | succ k ih =>
    simp only [List.replicate_succ,pathEnd,Nat.cast_succ]
    rw [ih]
    simp [advance,add_assoc,add_comm,add_left_comm]

theorem endAxial (base x : Site n) :
    pathEnd base (fourAxis (offsets base x 0) (offsets base x 1)
      (offsets base x 2) (offsets base x 3))=x := by
  simp only [fourAxis,pathEnd_append,endRun0,endRun1,endRun2,endRun3,
    offsets,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three]
  rcases base with ⟨b0,b1,b2,b3⟩
  rcases x with ⟨x0,x1,x2,x3⟩
  simp [add_comm]

noncomputable def axialPotential (a : Cochain n) (base x : Site n) : ℝ :=
  pathSum a base (fourAxis (offsets base x 0) (offsets base x 1)
    (offsets base x 2) (offsets base x 3))

/-- Split at the literal ordered j-axis run, keeping all actual prior
occurrences even when native coordinates repeat. -/
def axisPre (x : Fin 4→ℕ) (j : Fin 4) : List (Fin 4) :=
  if j=0 then List.replicate (x 0) 0
  else if j=1 then List.replicate (x 0) 0 ++ List.replicate (x 1) 1
  else if j=2 then List.replicate (x 0) 0 ++ List.replicate (x 1) 1 ++ List.replicate (x 2) 2
  else fourAxis (x 0) (x 1) (x 2) (x 3)

def axisTail (x : Fin 4→ℕ) (j : Fin 4) : List (Fin 4) :=
  if j=0 then List.replicate (x 1) 1 ++ List.replicate (x 2) 2 ++ List.replicate (x 3) 3
  else if j=1 then List.replicate (x 2) 2 ++ List.replicate (x 3) 3
  else if j=2 then List.replicate (x 3) 3 else []

theorem axialSplit (x : Fin 4→ℕ) (j : Fin 4) :
    axisPre x j ++ axisTail x j = fourAxis (x 0) (x 1) (x 2) (x 3) := by
  fin_cases j <;> simp [axisPre,axisTail,fourAxis,List.append_assoc]

theorem offsetInc (b x : Fin n) (hn : 1<n) (h : (x-b).val+1<n) :
    (x+1-b).val=(x-b).val+1 := by
  rw [add_sub_right_comm]
  have h1 : (1:Fin n).val=1 := by rw [Fin.val_one' n,Nat.mod_eq_of_lt hn]
  have hb : (x-b).val+(1:Fin n).val<n := by rw [h1]; exact h
  rw [Fin.val_add_eq_of_add_lt hb,h1]

theorem offsets_advance (base x : Site n) (j : Fin 4) (hn:1<n)
    (h : offsets base x j+1<n) (i : Fin 4) :
    offsets base (advance x j) i=offsets base x i+(if i=j then 1 else 0) := by
  fin_cases j <;> fin_cases i <;>
    simp [offsets,advance] at h ⊢
  all_goals exact offsetInc _ _ hn h

theorem axialInsert (x : Fin 4→ℕ) (j : Fin 4) :
    axisPre x j++j::axisTail x j =
      fourAxis (x 0+(if (0:Fin 4)=j then 1 else 0))
        (x 1+(if (1:Fin 4)=j then 1 else 0))
        (x 2+(if (2:Fin 4)=j then 1 else 0))
        (x 3+(if (3:Fin 4)=j then 1 else 0)) := by
  fin_cases j <;> simp [axisPre,axisTail,fourAxis,List.replicate_succ',List.append_assoc]

theorem tailLength (x : Fin 4→ℕ) (j : Fin 4) (B : ℕ) (h : ∀ i,x i≤B) :
    (axisTail x j).length≤4*B := by
  have h0:=h 0
  have h1:=h 1
  have h2:=h 2
  have h3:=h 3
  fin_cases j <;> simp [axisTail] <;> omega

/-- Actual full possible plaquette ledger of the generated axial terms
on a declared native positive-link patch R. Nothing inferred by
selecting nonzero curvature coefficients. -/
def axialPatchCurls (base : Site n) (R : Finset (Link n)) : Finset (CurlRead n) := by
  classical
  exact R.biUnion fun e=>
    (curlReads (pathEnd base (axisPre (offsets base e.1) e.2)) e.2
      (axisTail (offsets base e.1) e.2)).toFinset

/-- Generate the actual local axial witnesses on base-relative lifted
patch of side B, whose full positive-link endpoint remains in that lift. -/
noncomputable def generateAxialWitness (a : Cochain n) (base : Site n)
    (R : Finset (Link n)) (B : ℕ) (hn:1<n)
    (h : ∀ e∈R,(∀ i,offsets base e.1 i≤B) ∧ offsets base e.1 e.2+1<n)
    (e : Link n) (he:e∈R) :
    AxialWitness a (axialPotential a base) base e (axialPatchCurls base R) (4*B) where
  pre := axisPre (offsets base e.1) e.2
  tail := axisTail (offsets base e.1) e.2
  end_eq := by rw [axialSplit]; exact endAxial base e.1
  val_eq := by unfold axialPotential; rw [axialSplit]
  next_eq := by
    unfold axialPotential
    simp_rw [offsets_advance base e.1 e.2 hn (h e he).2]
    rw [axialInsert]
  len := tailLength _ _ _ (h e he).1
  reads := by
    classical
    intro f hf
    unfold axialPatchCurls
    exact Finset.mem_biUnion.mpr ⟨e,he,by simpa using hf⟩

end XuGap.ActualNativeAxialWitnessGenerator851
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.endRun0
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.endRun1
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.endRun2
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.endRun3
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.endAxial
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.axialSplit
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.offsetInc
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.offsets_advance
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.axialInsert
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.tailLength
#print axioms XuGap.ActualNativeAxialWitnessGenerator851.generateAxialWitness
