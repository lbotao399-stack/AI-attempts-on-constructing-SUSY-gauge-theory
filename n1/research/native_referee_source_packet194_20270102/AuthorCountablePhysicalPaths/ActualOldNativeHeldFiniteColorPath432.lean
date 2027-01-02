import ActualOldNativeFixedThreeListWick432
import ActualFiniteColorCommonChartPath432

/-! Exact existing original countable-color path kept finite across a
held draw via its actual between-chart shape isomorphism. The path type
is the literal subtype of one base keep, never resampled; the complete
color block is evaluated before its entry read. Fixed weight supplied
by the actual original same-weight theorem, not as a numerical price
callback. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
  XuGap.ActualGeneratedComponentIntegrated851
noncomputable section
variable {Z I J K Q Read:Type}
variable (A:ActualCountableColorPath I J Read)(B:Z→ActualCountableColorPath I J Read)
variable (agree:Z→Read→Prop)
variable (h:∀z,ActualCountablePathReadAgreement432 A (B z) (agree z))
variable (F:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:Q≃J×Fin 3)

def actualOldNativeHeldFiniteColorPath432:ActualOldNativeHeldPathFamily432 Z K Q where
  shape:=actualFinitePathReindex432 (actualFiniteColorPathMatrix432 A F) f g
  coeff z i j p:=(B z).coeff (f i).1 (g j).1 ((h z).shape (f i).1 (g j).1 p.1) (f i).2 (g j).2

theorem actualOldNativeHeldFiniteColorPathAt432(z:Z):
    (actualOldNativeHeldFiniteColorPath432 A B agree h F f g).at z=
      actualFinitePathReindex432 (actualFiniteColorChartMatrix432 A (B z) (h z).shape F) f g:=by
  -- All fields except weight definitionally coincide; the old actual
  -- sameWeight identity equates this exact stored path's weight.
  unfold actualOldNativeHeldFiniteColorPath432 ActualOldNativeHeldPathFamily432.at
  have hw:(actualFinitePathReindex432 (actualFiniteColorPathMatrix432 A F) f g).weight=
      (actualFinitePathReindex432 (actualFiniteColorChartMatrix432 A (B z) (h z).shape F) f g).weight:=by
    funext i j p
    exact (h z).sameWeight (f i).1 (g j).1 p.1
  let base:=actualFinitePathReindex432 (actualFiniteColorPathMatrix432 A F) f g
  let next:=actualFinitePathReindex432 (actualFiniteColorChartMatrix432 A (B z) (h z).shape F) f g
  let W:={w:∀i j,base.Path i j→ℝ // ∀i j p,0≤w i j p}
  let mk:W→PathMatrix K Q:=fun w=>
    {Path:=base.Path,finite:=base.finite,coef:=next.coef,weight:=w.val,weight_nonneg:=w.property}
  change mk ⟨base.weight,base.weight_nonneg⟩=mk ⟨next.weight,next.weight_nonneg⟩
  apply congrArg mk
  exact Subtype.ext hw

/-- The actual old chosen path reads remain the same on every exact
held chart even when numerical coefficient varies with the draw. -/
theorem actualOldNativeHeldFiniteColorPathReads432(z:Z)(i:K)(j:Q)
    (p:(actualOldNativeHeldFiniteColorPath432 A B agree h F f g).shape.Path i j):
    (B z).reads (f i).1 (g j).1 ((h z).shape (f i).1 (g j).1 p.1)=
      A.reads (f i).1 (g j).1 p.1:=
  ((h z).sameReads (f i).1 (g j).1 p.1).symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFiniteColorPath432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFiniteColorPathAt432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFiniteColorPathReads432
