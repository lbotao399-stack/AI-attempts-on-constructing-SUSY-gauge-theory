import ActualPortHeatPairProjectionAction432
import ActualPortHermitianCFCEigen432
/-! Exact CFC spectral decomposition for a complete actual paired
orthonormal roster. All eigenvalues, cross orthogonality and spanning
are explicit; the separate genuine H basis construction must supply
them, not an arbitrary chosen pair table. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n ι:Type*}[Fintype n][LinearOrder n][Fintype ι][DecidableEq ι]
theorem actualPortHeatCFCPairRoster432(H:Op n)(hH:H.IsHermitian)(f:ℝ→ℝ)
    (lam:ι→ℝ)(u v:ι→n→ℂ)
    (hu:∀i,H *ᵥ u i=(lam i:ℂ) • u i)
    (hv:∀i,H *ᵥ v i=(lam i:ℂ) • v i)
    (hUU:∀i j,dotProduct (fun k=>star (u i k)) (u j)=if i=j then 1 else 0)
    (hVV:∀i j,dotProduct (fun k=>star (v i k)) (v j)=if i=j then 1 else 0)
    (hUV:∀i j,dotProduct (fun k=>star (u i k)) (v j)=0)
    (hVU:∀i j,dotProduct (fun k=>star (v i k)) (u j)=0)
    (hSpan:∀x:n→ℂ,∃a b:ι→ℂ,x=(∑i,a i • u i)+(∑i,b i • v i)):
    cfc f H=∑i,(f (lam i):ℂ) • actualPortHeatPairProjection432 (u i) (v i):=by
  let Q:Op n:=∑i,(f (lam i):ℂ) • actualPortHeatPairProjection432 (u i) (v i)
  have hQu:∀j,Q *ᵥ u j=(f (lam j):ℂ) • u j:=by
    intro j
    unfold Q
    rw [Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec,actualPortHeatPairProjectionAction432,hUU,hVU,
      zero_smul,add_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne;simp [hne]
    · simp
  have hQv:∀j,Q *ᵥ v j=(f (lam j):ℂ) • v j:=by
    intro j
    unfold Q
    rw [Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec,actualPortHeatPairProjectionAction432,hUV,hVV,
      zero_smul,zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne;simp [hne]
    · simp
  have hx:∀x:n→ℂ,cfc f H *ᵥ x=Q *ᵥ x:=by
    intro x
    obtain ⟨a,b,hx⟩:=hSpan x
    rw [hx,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_sum,Matrix.mulVec_sum,
      Matrix.mulVec_sum,Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul,actualPortHermitianCFCEigen432 H hH f _ _ (hu _),
      actualPortHermitianCFCEigen432 H hH f _ _ (hv _),hQu,hQv]
  ext i j
  have h:=congrFun (hx (Pi.single j (1:ℂ))) i
  change cfc f H i j = Q i j
  simpa [Matrix.mulVec_single_one] using h
end
end Paper
#print axioms Paper.actualPortHeatCFCPairRoster432
