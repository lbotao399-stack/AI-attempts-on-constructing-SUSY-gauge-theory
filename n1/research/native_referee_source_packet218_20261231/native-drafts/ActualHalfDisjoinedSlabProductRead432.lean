import ActualPrePointBoundaryRead432
import ActualHalfDisjoinedOSCore432

/-! Exact finite actual slab-word composition in the original
selected W, before point evaluation. Adjacent slab translation
moves existing tail tests; multiplying the local operators reads
the literal assembled physical word. No factorization of W. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper
open scoped InnerProductSpace BigOperators
noncomputable section
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type}

def actualHalfSlabAssembled (row : I→V×Test) (shift : I→Word V→Word V) :
    List I→Word V→Word V
  | [],w=>w
  | i::l,w=>row i::shift i (actualHalfSlabAssembled row shift l w)

theorem actualHalfSlabAssembledHalfDisjoined (row : I→V×Test) (shift : I→Word V→Word V)
    (h : ∀ i w,HalfDisjoined w→HalfDisjoined (row i::shift i w)) (l : List I) (w : Word V)
    (hw : HalfDisjoined w) : HalfDisjoined (actualHalfSlabAssembled row shift l w) := by
  induction l with
  | nil => exact hw
  | cons i l ih => exact h _ _ ih

/-- Physical bounded slab product acts on the same word class
by one literal finite append/shift sequence. -/
theorem actualHalfSlabProductVector
    (vec : Word V→H) (row : I→V×Test) (shift : I→Word V→Word V)
    (A : I→BoundedRow H) (hp : ∀ i w,HalfDisjoined w→HalfDisjoined (row i::shift i w))
    (read : ∀ i w,HalfDisjoined w→A i (vec w)=vec (row i::shift i w))
    (l : List I) (w : Word V) (hw : HalfDisjoined w) :
    ((l.map A).prod) (vec w)=vec (actualHalfSlabAssembled row shift l w) := by
  induction l with
  | nil => simp [actualHalfSlabAssembled]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,ContinuousLinearMap.mul_apply,ih]
    rw [read _ _ (actualHalfSlabAssembledHalfDisjoined row shift hp l w hw)]
    rfl

/-- The vacuum read of the full finite slab product is exactly
one selected normalized W value on its physical assembled word. -/
theorem actualHalfSlabProductVacuumRead
    (W : Word V→ℂ) (vec : Word V→H) (refl : Word V→Word V)
    (row : I→V×Test) (shift : I→Word V→Word V)
    (A : I→BoundedRow H) (hp : ∀ i w,HalfDisjoined w→HalfDisjoined (row i::shift i w))
    (read : ∀ i w,HalfDisjoined w→A i (vec w)=vec (row i::shift i w))
    (hGram : ∀ u v,HalfDisjoined u→HalfDisjoined v→⟪vec u,vec v⟫_ℂ=W (refl u++v))
    (hempty : HalfDisjoined ([]:Word V)) (hrefl : refl []=[])
    (l : List I) :
    ⟪vec [],((l.map A).prod) (vec [])⟫_ℂ=W (actualHalfSlabAssembled row shift l []) := by
  rw [actualHalfSlabProductVector vec row shift A hp read l [] hempty,
    hGram _ _ hempty (actualHalfSlabAssembledHalfDisjoined row shift hp l [] hempty),
    hrefl,List.nil_append]

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfSlabProductVacuumRead
