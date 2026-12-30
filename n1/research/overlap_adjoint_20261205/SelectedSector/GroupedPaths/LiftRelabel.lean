import GroupedPaths.LiftRows

/-! Move physical spin and color coordinates through arbitrary bijections, including the direct sum of the occupied and complementary slots. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
variable {n : ℕ} [NeZero n] {α : ℝ}
variable {Ω : Type} {U : Ω → Config n} {δ : ℝ}
variable {I J K : Type} {X : I → Site n} {Y : J → Site n} {Z : K → Site n}
variable [Fintype I] [Fintype J] [Fintype K]
    {F : LiftTable α X Y} {G : LiftTable α Y Z} {H : LiftTable α X Z}
    {a b : ℝ}

variable {L M N : Type} [Fintype L] [Fintype M] [Fintype N]

theorem Admits.relabel {V : Ω → Matrix I J ℂ}
    (h : Admits α V a) (l : L ≃ I) (m : M ≃ J) :
    Admits α (fun u => (V u).submatrix l m) a := by
  obtain ⟨A,c,e⟩ := h
  let B : Paths Ω α L M := ⟨fun i j => A.get (l i) (m j)⟩
  refine ⟨B, ⟨fun i => ?_, fun j => ?_⟩, fun u => ?_⟩
  · exact (m.sum_comp (fun j => A.price (l i) j)).trans_le (c.1 (l i))
  · exact (l.sum_comp (fun i => A.price i (m j))).trans_le (c.2 (m j))
  · exact congrArg (fun W : Matrix I J ℂ => W.submatrix l m) (e u)

def LiftTable.native (F : LiftTable α X Y) (U : Ω → Config n)
    (l : L ≃ I × Fin 3) (m : M ≃ J × Fin 3) (u : Ω) :=
  ((F.lines U).read u).submatrix l m

theorem LiftTable.native_cost (p : F.bounds LiftKernel.cost a)
    (l : L ≃ I × Fin 3) (m : M ≃ J × Fin 3) :
    Admits α (F.native U l m) (3*a) :=
  (show Admits α (F.lines U).read (3*a) from
    ⟨F.lines U, F.lines_both p, fun _ => rfl⟩).relabel l m

theorem LiftTable.product.native_defect (e : F.product G H) (ha : 0 ≤ α) (h : WeakChart U δ)
    (p : F.bounds LiftKernel.first a) (q : G.bounds LiftKernel.first b)
    (l : L ≃ I × Fin 3) (m : M ≃ J × Fin 3) (r : N ≃ K × Fin 3) :
    Admits α (fun u => F.native U l m u * G.native U m r u - H.native U l r u)
      (6*δ*a*b) := by
  refine ((e.defect ha h p q).relabel l r).congr (fun u => ?_)
  unfold LiftTable.native
  rw [Matrix.submatrix_mul_equiv]
  rfl

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Admits.relabel
#print axioms XuGap.GroupedPaths.LiftTable.native
#print axioms XuGap.GroupedPaths.LiftTable.native_cost
#print axioms XuGap.GroupedPaths.LiftTable.product.native_defect
