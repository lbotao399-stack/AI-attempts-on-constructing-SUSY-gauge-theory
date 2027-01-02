import GroupedPaths.LiftComposition

/-! Rectangular tables with spin, site and blocking labels. Each nonzero Fourier coefficient ends at the physical column. Color is always the original adjoint representation. -/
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

structure LiftTable (α : ℝ) (X : I → Site n) (Y : J → Site n) where
  get : I → J → LiftKernel α
  edge : ∀ i j, (get i j).endsAt (X i) (Y j)

variable (F : LiftTable α X Y) (G : LiftTable α Y Z)

def LiftTable.lines (U : Ω → Config n) : Paths Ω α (I × Fin 3) (J × Fin 3) :=
  ⟨fun i j => (F.get i.1 j.1).line U (X i.1) i.2 j.2⟩

def LiftTable.error [Fintype J] (h : WeakChart U δ) : Paths Ω α (I × Fin 3) (K × Fin 3) :=
  ⟨fun i k => Entry.collect
    (fun j => (F.get i.1 j).defect (G.get j k.1) h (X i.1) i.2 k.2)
    (hasSum_fintype _).summable⟩

def LiftTable.product [Fintype J] (H : LiftTable α X Z) : Prop :=
  ∀ i k v, (H.get i k).coeff v = ∑ j, (F.get i j).convolve (G.get j k) v

theorem LiftTable.error_price [Fintype J] (h : WeakChart U δ) (i : I × Fin 3) (k : K × Fin 3) :
    (F.error G h).price i k =
      2*δ*∑ j, (F.get i.1 j).first*(G.get j k.1).first := by
  simp only [Paths.price,error,Entry.collect_total,tsum_fintype,LiftKernel.defect_cost,
    Finset.mul_sum,mul_assoc]

theorem LiftTable.line_price (i : I × Fin 3) (j : J × Fin 3) :
    (F.lines U).price i j = (F.get i.1 j.1).cost := rfl

variable [Fintype J] {F : LiftTable α X Y} {G : LiftTable α Y Z} {H : LiftTable α X Z}

theorem LiftTable.product.read (e : F.product G H) (ha : 0 ≤ α) (h : WeakChart U δ) (u : Ω) :
    (F.error G h).read u = (F.lines U).read u * (G.lines U).read u - (H.lines U).read u := by
  ext i k
  let r (v : LiftVector) := actualRouteEntry (U u) (X i.1) (canonicalRoute v) i.2 k.2
  have hr (v) : ‖r v‖ ≤ 1 := route_norm _ _ _ _ _
  have s (j : J) (_ : j ∈ Finset.univ) := ((F.get i.1 j).regroup (G.get j k.1) ha r hr).1
  have eq : ((H.lines U).read u) i k =
      ∑ j, ∑' v, (F.get i.1 j).convolve (G.get j k.1) v * r v := by
    rw [← Summable.tsum_finsetSum s]
    change (∑' v, (H.get i.1 k.1).coeff v * r v) = _
    simp only [e i.1 k.1, Finset.sum_mul]
  rw [Matrix.sub_apply,eq, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Paths.read,error,Entry.collect_read _ _ ha,tsum_fintype, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact (F.get i.1 j).defect_read (G.get j k.1) h (X i.1) (Y j) i.2 k.2 u
    (F.edge i.1 j) ha

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.LiftTable
#print axioms XuGap.GroupedPaths.LiftTable.lines
#print axioms XuGap.GroupedPaths.LiftTable.error
#print axioms XuGap.GroupedPaths.LiftTable.product
#print axioms XuGap.GroupedPaths.LiftTable.error_price
#print axioms XuGap.GroupedPaths.LiftTable.line_price
#print axioms XuGap.GroupedPaths.LiftTable.product.read
