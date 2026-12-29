import XuGap.ActualU03FittedScalarHistory948

/-! One and the same original physical partition and marked
numerator, with exact actual fitted-array scalar removed at each
level. The geometric bound does not assume an interacting vacuum
lower bound; it transports the supplied initial one. -/
noncomputable section
namespace XuGap.ActualU03FittedPartition948
open XuGap.ActualStationaryTrialHistory948
open XuGap.ActualU03FixedTrajectory948
open XuGap.ActualU03FittedScalarHistory948
open XuGap.ActualU03ScalarTransport948
variable {N:ℕ} {State:Type*}

theorem actual_partition_transport (T:TrialSource N State) (b:Trial N)
    (scalar:State→ℝ) (w:ℕ→ℝ) (V₀ L A Z:ℝ)
    (hV:0≤V₀) (hL:1<L) (hw:∀ s,0≤w s) (hmono:Monotone w)
    (hstep:∀ j:Fin N,
      |scalar ((T.reset j (b j.succ) (T.array b (N-1-j.val))).array) -
      scalar (T.array b (N-1-j.val))|≤w (j.val+1)*(V₀*L^j.val))
    (h0:Real.exp (-A*V₀)≤comp Z (scalarAt T b scalar 0)) :
    ∀ s≤N, Real.exp (-(A*V₀+w s*(V₀*L^s)/(L-1)))≤
      comp Z (scalarAt T b scalar s) := by
  intro s hs
  have h:=scalar_fitted_all_scales T b scalar w V₀ L hV hL hw hmono hstep s hs
  have hc : scalarAt T b scalar s-scalarAt T b scalar 0≤ w s*(V₀*L^s)/(L-1) :=
    (le_abs_self _).trans h
  calc
    _ ≤ Real.exp (-(scalarAt T b scalar s-scalarAt T b scalar 0)-A*V₀) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-(scalarAt T b scalar s-scalarAt T b scalar 0))*Real.exp (-A*V₀) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(scalarAt T b scalar s-scalarAt T b scalar 0))*comp Z (scalarAt T b scalar 0) :=
      mul_le_mul_of_nonneg_left h0 (Real.exp_nonneg _)
    _ = _ := by unfold comp; rw [←mul_assoc,←Real.exp_add]; congr 2; ring

theorem same_marked_ratio (T:TrialSource N State) (b:Trial N)
    (scalar:State→ℝ) (s:ℕ) (Z marked:ℝ) (hZ:Z≠0) :
    (Real.exp (-(scalarAt T b scalar s))*marked)/
      comp Z (scalarAt T b scalar s)=marked/Z :=
  actual_ratio_cancel Z _ hZ marked

end XuGap.ActualU03FittedPartition948
end

#print axioms XuGap.ActualU03FittedPartition948.actual_partition_transport
#print axioms XuGap.ActualU03FittedPartition948.same_marked_ratio
