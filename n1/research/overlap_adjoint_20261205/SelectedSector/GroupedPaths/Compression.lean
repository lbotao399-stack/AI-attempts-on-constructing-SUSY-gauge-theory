import GroupedPaths.TargetColumns

/-! The same fine and coarse fields determine the projection, the dressed row, both arguments and both components of the inverse. The comparison projection of the incoming word remains an independent input. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open Matrix
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] {α t δ : ℝ}

structure Transfer (Ω F G J : Type) where
  P : Ω → Matrix F F ℂ
  H : Ω → Matrix G G ℂ
  AF : Ω → Matrix J F ℂ
  AG : Ω → Matrix J G ℂ
  B : Ω → Matrix F F ℂ

variable (V : Transfer Ω F G J)

def Transfer.projection (x : Ω) := occupiedPair (V.P x) (V.H x)
def Transfer.row (x : Ω) := transitionRow (V.AF x) (V.B x) (V.AG x)
def Transfer.compressed (x : Ω) := V.row x * V.projection x

structure CompressionData (α t δ : ℝ) (V : Transfer Ω F G J)
    (P₀ : Ω → Matrix (F ⊕ G) (F ⊕ G) ℂ) (R₀ A₀ : Ω → Matrix J (F ⊕ G) ℂ)
    (D : Ω → Matrix (F ⊕ G) J ℂ) : Prop where
  fine : ∀ x, V.P x * V.P x = V.P x
  coarse : ∀ x, V.H x * V.H x = V.H x
  graph : Admits α (fun x => V.B x - 1) δ
  proj : LiftBounds α t δ V.projection P₀
  row : LiftBounds α t δ V.row R₀
  product : Admits α (fun x => R₀ x * P₀ x - A₀ x) (δ*t^6)
  lift : Admits α D (t^5)
  rangeError : Admits α (fun x => P₀ x * D x - D x) (δ*t^11)
  rightError : Admits α (fun x => 1 - A₀ x * D x) (δ*t^11)
  leftError : Admits α (fun x => P₀ x - D x * A₀ x) (δ*t^11)

variable {V : Transfer Ω F G J} {P₀ : Ω → Matrix (F ⊕ G) (F ⊕ G) ℂ}
    {R₀ A₀ : Ω → Matrix J (F ⊕ G) ℂ} {D : Ω → Matrix (F ⊕ G) J ℂ}
    (data : CompressionData α t δ V P₀ R₀ A₀ D) (ht : SmallChart t δ) (ha : 0 ≤ α)

include data ht ha in
theorem CompressionData.error :
    Admits α (fun x => V.compressed x - A₀ x) (4*δ*t^6) :=
  data.row.product ht ha data.proj data.product

include data ht ha in
theorem CompressionData.inverse :
    ∃ C, Resolves V.projection V.compressed C ∧ Admits α C (4*t^5) := by
  have idem (x : Ω) : V.projection x * V.projection x = V.projection x :=
    occupied_idem _ _ (data.fine x) (data.coarse x)
  have k (x : Ω) : V.compressed x * V.projection x = V.compressed x := by
    rw [Transfer.compressed, Matrix.mul_assoc, idem x]
  exact lifted_inverse ht ha data.proj (data.error ht ha) data.lift idem k
    data.rangeError data.rightError data.leftError

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Transfer
#print axioms XuGap.GroupedPaths.Transfer.projection
#print axioms XuGap.GroupedPaths.Transfer.row
#print axioms XuGap.GroupedPaths.Transfer.compressed
#print axioms XuGap.GroupedPaths.CompressionData
#print axioms XuGap.GroupedPaths.CompressionData.error
#print axioms XuGap.GroupedPaths.CompressionData.inverse
