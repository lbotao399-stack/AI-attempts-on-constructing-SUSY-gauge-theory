import GroupedPaths.LiftConvolution

/-! Compose on the physical intermediate site, with the entire color sum inside the grouped difference. Only nonzero coefficients have an endpoint requirement. -/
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

variable (F G : LiftKernel α) (h : WeakChart U δ)
    (x y : Site n) (i j : Fin 3) (u : Ω)

def LiftKernel.endsAt : Prop :=
  ∀ z, F.coeff z ≠ 0 → endSigned x (canonicalRoute z) = y

theorem LiftKernel.defect_read (edge : F.endsAt x y) (ha : 0 ≤ α) :
    (F.defect G h x i j).read u =
      (∑ k : Fin 3, (F.line U x i k).read u * (G.line U y k j).read u) -
      ∑' v, F.convolve G v * actualRouteEntry (U u) x (canonicalRoute v) i j := by
  let l (k : Fin 3) (p : LiftVector × LiftVector) :=
    (F.line U x i k).value u p.1 * (G.line U y k j).value u p.2
  let r (v : LiftVector) := actualRouteEntry (U u) x (canonicalRoute v) i j
  have cap (v) : ‖r v‖ ≤ 1 := route_norm _ _ _ _ _
  have s (k : Fin 3) (_ : k ∈ Finset.univ) : Summable (l k) :=
    summable_mul_of_summable_norm ((F.line U x i k).summable ha u).norm
      ((G.line U y k j).summable ha u).norm
  have e (p : LiftVector × LiftVector) :
      (F.defect G h x i j).value u p =
      (∑ k, l k p) - F.coeff p.1 * G.coeff p.2 * r (p.1+p.2) := by
    dsimp only [defect, l, line, r]
    rw [actualProductDefectExact]
    by_cases z : F.coeff p.1 = 0
    · simp only [z, zero_mul]
    · rw [edge p.1 z]
      rfl
  refine (tsum_congr e).trans ?_
  refine ((summable_sum s).tsum_sub (F.paired G ha r cap)).trans ?_
  rw [Summable.tsum_finsetSum s, (F.regroup G ha r cap).2]
  exact congrArg (fun b => b - ∑' v, F.convolve G v * r v) (Finset.sum_congr rfl
    (fun k _ => (tsum_mul_tsum_of_summable_norm ((F.line U x i k).summable ha u).norm
      ((G.line U y k j).summable ha u).norm).symm))

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.LiftKernel.endsAt
#print axioms XuGap.GroupedPaths.LiftKernel.defect_read
