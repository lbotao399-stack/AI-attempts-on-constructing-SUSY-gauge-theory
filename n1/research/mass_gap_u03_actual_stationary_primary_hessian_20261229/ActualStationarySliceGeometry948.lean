import XuGap.NativeStationaryInverseRow947
import XuGap.ActualNativePhysicalSignSize

/-! True slice-coordinate subset of the native torus: one shortest
lift per actual coordinate gives a uniform row sum without a volume
factor. No assumption of translation invariant Hessian. -/
noncomputable section
namespace XuGap.ActualStationarySliceGeometry948
open scoped BigOperators
open Matrix
open XuGap.NativeStationaryInverseRow947 XuGap.NativeStationaryHessianInverseDecay947
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativePhysicalSignSize XuGap.NativeGWMatrixProjection947
variable {I : Type*} {n m : ℕ} [NeZero n]

def lift (x y : Site n) : Index := (torusNatDist_spec n x y).choose

theorem lift_shift (x y : Site n) : torusShift n x (lift x y)=y :=
  (torusNatDist_spec n x y).choose_spec.1

theorem lift_length (x y : Site n) : indexLength (lift x y) = torusNatDist n x y := by
  rw [←indexNatLength_cast]
  exact_mod_cast (torusNatDist_spec n x y).choose_spec.2

def sliceDistance (coord : I → Site n × Fin m) (i j : I) : ℝ := torusNatDist n (coord i).1 (coord j).1

def sliceLift (coord : I → Site n × Fin m) (o i : I) : Fin m × Index :=
  ((coord i).2,lift (coord o).1 (coord i).1)

theorem sliceLift_injective (coord : I → Site n × Fin m) (hc : Function.Injective coord) (o : I) :
    Function.Injective (sliceLift coord o) := by
  intro i j h
  apply hc
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext _ h1
  change lift (coord o).1 (coord i).1 = lift (coord o).1 (coord j).1 at h2
  rw [←lift_shift (coord o).1 (coord i).1, ←lift_shift (coord o).1 (coord j).1, h2]

theorem sliceLift_metric (coord : I → Site n × Fin m) (o i : I) :
    indexLength (sliceLift coord o i).2 ≤ 4*sliceDistance coord o i := by
  rw [sliceLift,lift_length,sliceDistance]
  have h : 0 ≤ (torusNatDist n (coord o).1 (coord i).1 : ℝ) := by positivity
  linarith

theorem slice_diag (coord : I → Site n × Fin m) (i : I) : sliceDistance coord i i=0 := by
  have h := torusNatDist_le n (coord i).1 (coord i).1 0 (torusShift_zero _ _)
  have z : indexNatLength (0:Index)=0 := by simp [indexNatLength]
  rw [z] at h
  unfold sliceDistance
  exact_mod_cast Nat.eq_zero_of_le_zero h

theorem slice_symm (coord : I → Site n × Fin m) (i j : I) : sliceDistance coord i j = sliceDistance coord j i := by
  unfold sliceDistance
  rw [torusNatDist_symm]

theorem slice_triangle (coord : I → Site n × Fin m) (i j k : I) :
    sliceDistance coord i k ≤ sliceDistance coord i j + sliceDistance coord j k := by
  unfold sliceDistance
  exact_mod_cast torusNatDist_triangle n (coord i).1 (coord j).1 (coord k).1

theorem slice_diff (coord : I → Site n × Fin m) (o i j : I) :
    |sliceDistance coord o i-sliceDistance coord o j|≤sliceDistance coord i j := by
  rw [abs_le]
  constructor
  · linarith [slice_triangle coord o i j]
  · linarith [slice_triangle coord o j i,slice_symm coord j i]

variable [Fintype I] [DecidableEq I]

/-- Same actual Hessian inverse A*B=1 on the genuine tree-slice
index subset, with one coordinate per native link/color/direction.
Native inverse weighted row/column sums follow without a period factor. -/
theorem slice_inverse_bound (coord : I → Site n × Fin m) (hc : Function.Injective coord)
    (a M γ c r : ℝ) (A B : Matrix I I ℂ)
    (hAB : A*B=1) (hγ : 0<γ) (hc0 : 0<c) (hca : c≤a) (hM : 0≤M) (hcM : c*M≤γ/2) (hrc : r<c)
    (hrow : ∀ i, ∑ j, sliceDistance coord i j*Real.exp (a*sliceDistance coord i j)*‖A i j‖≤M)
    (hcol : ∀ j, ∑ i, sliceDistance coord i j*Real.exp (a*sliceDistance coord i j)*‖A i j‖≤M)
    (hGap : ∀ v:Euc I,γ*‖v‖≤‖Matrix.toEuclideanLin A v‖) (o : I) :
    (∑ i,Real.exp (r*sliceDistance coord o i)*‖B o i‖)≤
      (2/γ)*(m:ℝ)*(∑' z:Index,inverseEnvelope ((c-r)/4) z) ∧
    (∑ i,Real.exp (r*sliceDistance coord i o)*‖B i o‖)≤
      (2/γ)*(m:ℝ)*(∑' z:Index,inverseEnvelope ((c-r)/4) z) := by
  have hB := hessian_inverse_entry_decay (sliceDistance coord) a M γ c A B hAB hγ hc0 hca hM hcM
    (fun i j=>by unfold sliceDistance; positivity) (slice_diag coord) (slice_symm coord)
    (slice_diff coord) hrow hcol hGap
  exact ⟨inverse_row_decay _ c r γ hrc hγ B hB m o (sliceLift coord o) (sliceLift_injective coord hc o)
      (sliceLift_metric coord o),
    inverse_col_decay _ c r γ hrc hγ B hB (slice_symm coord) m o (sliceLift coord o)
      (sliceLift_injective coord hc o) (sliceLift_metric coord o)⟩

end XuGap.ActualStationarySliceGeometry948
end

#print axioms XuGap.ActualStationarySliceGeometry948.sliceLift_injective
#print axioms XuGap.ActualStationarySliceGeometry948.sliceLift_metric
#print axioms XuGap.ActualStationarySliceGeometry948.slice_inverse_bound
