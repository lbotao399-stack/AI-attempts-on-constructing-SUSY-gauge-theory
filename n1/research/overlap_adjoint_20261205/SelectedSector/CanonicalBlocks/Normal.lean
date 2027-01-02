import CanonicalBlocks.Mode

/-! Use the six cases and oriented recursion of OriginalRawComparisonNormal944, now in the occupied ordered Wick representation over an arbitrary physical mode type. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

inductive Normal where
  | zero | unit | creation | erasure | createErase | eraseCreate

open Normal

def nextMode : Bool → Normal → Normal
  | _,zero => zero
  | true,unit => creation
  | false,unit => erasure
  | true,creation => zero
  | false,creation => eraseCreate
  | true,erasure => createErase
  | false,erasure => zero
  | true,createErase => zero
  | false,createErase => erasure
  | true,eraseCreate => creation
  | false,eraseCreate => zero

def normal : List Bool → Normal
  | [] => unit
  | b::t => nextMode b (normal t)

def modeOp (c : S → S → ℂ) (j : F × Bool ↪ S) (i : F) : Normal → Module.End ℂ (space S)
  | zero => 0
  | unit => 1
  | creation => op c (j (i,true))
  | erasure => op c (j (i,false))
  | createErase => op c (j (i,true)) * op c (j (i,false))
  | eraseCreate => op c (j (i,false)) * op c (j (i,true))

include K in
theorem next_op (i : F) (b : Bool) (k : Normal) :
    modeOp c j i (nextMode b k) = op c (j (i,b)) * modeOp c j i k := by
  have ce := triple K (i := (i,true)) (k := (i,false)) rfl (by simp)
  have ec := triple K (i := (i,false)) (k := (i,true)) rfl (by simp)
  cases b <;> cases k <;>
    simp [nextMode,modeOp,← mul_assoc,mode_square K,ce,ec]

include K in
theorem normal_op (i : F) (w : List Bool) :
    ops c (w.map (fun b => j (i,b))) = modeOp c j i (normal w) := by
  induction w with
  | nil => rfl
  | cons b t ih => rw [List.map_cons,ops_cons,ih,normal,next_op K]

def terms (i : F) : Normal → List (ℂ × List (F × Bool))
  | zero => []
  | unit => [(1,[])]
  | creation => [(1,[(i,true)])]
  | erasure => [(1,[(i,false)])]
  | createErase => [(1,[(i,true),(i,false)]),(1/2,[])]
  | eraseCreate => [(1,[(i,false),(i,true)]),(1/2,[])]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.Normal
#print axioms XuGap.CanonicalBlocks.nextMode
#print axioms XuGap.CanonicalBlocks.normal
#print axioms XuGap.CanonicalBlocks.modeOp
#print axioms XuGap.CanonicalBlocks.next_op
#print axioms XuGap.CanonicalBlocks.normal_op
#print axioms XuGap.CanonicalBlocks.terms
