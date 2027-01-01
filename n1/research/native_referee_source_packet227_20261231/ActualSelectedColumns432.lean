import ActualSelectedCurrent432

/-! The same countable selection carries forward+inverse entries.
All selected minimal columns retain literal invertibility, and the
actual current-plane inverse is selected together with them. -/
namespace ChargeCalibration
open Filter Topology LatticeGap Matrix
open scoped BigOperators
noncomputable section

theorem matrixEquiv_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (E : (n→ℂ) ≃ₗ[ℂ] (n→ℂ)) :
    LinearMap.toMatrix' E.toLinearMap * LinearMap.toMatrix' E.symm.toLinearMap = 1 ∧
    LinearMap.toMatrix' E.symm.toLinearMap * LinearMap.toMatrix' E.toLinearMap = 1 := by
  have h1 : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by
    ext x
    exact E.apply_symm_apply x
  have h2 : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by
    ext x
    exact E.symm_apply_apply x
  rw [← LinearMap.toMatrix'_comp,h1,← LinearMap.toMatrix'_comp,h2,LinearMap.toMatrix'_id]

def evenColumnKey {m : ℕ} (q : ℕ) (which : Fin 2) (r t : LowEvenIndex) :
    SelectedCoordinate m := .inr (.inr (.inr (.inr (.inl (q,which,r,t)))))

def oddColumnKey {m : ℕ} (q : ℕ) (which : Fin 2) (r t : LowOddIndex) :
    SelectedCoordinate m := .inr (.inr (.inr (.inr (.inr (.inl (q,which,r,t))))))

def selectedEvenMatrix {m : ℕ} (b : SelectedCoordinate m → ℂ) (q : ℕ) (which : Fin 2) :
    Matrix LowEvenIndex LowEvenIndex ℂ := fun r t => b (evenColumnKey q which r t)

def selectedOddMatrix {m : ℕ} (b : SelectedCoordinate m → ℂ) (q : ℕ) (which : Fin 2) :
    Matrix LowOddIndex LowOddIndex ℂ := fun r t => b (oddColumnKey q which r t)

theorem selectedEven_inverse {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t))) (q : ℕ) :
    selectedEvenMatrix b q 0*selectedEvenMatrix b q 1=1 ∧
      selectedEvenMatrix b q 1*selectedEvenMatrix b q 0=1 := by
  apply inverse_pair_limit
    (fun n => LinearMap.toMatrix' ((A.columns (c (j n))).inverse6 q).toLinearMap)
    (fun n => LinearMap.toMatrix' ((A.columns (c (j n))).inverse6 q).symm.toLinearMap)
  · intro r t
    simpa [LinearMap.toMatrix'_apply,ActualSelectionInput.coordinate,
      selectedEvenMatrix,evenColumnKey] using B (evenColumnKey q 0 r t)
  · intro r t
    simpa [LinearMap.toMatrix'_apply,ActualSelectionInput.coordinate,
      selectedEvenMatrix,evenColumnKey] using B (evenColumnKey q 1 r t)
  · exact Eventually.of_forall fun n => matrixEquiv_inverse ((A.columns (c (j n))).inverse6 q)

theorem selectedOdd_inverse {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t))) (q : ℕ) :
    selectedOddMatrix b q 0*selectedOddMatrix b q 1=1 ∧
      selectedOddMatrix b q 1*selectedOddMatrix b q 0=1 := by
  apply inverse_pair_limit
    (fun n => LinearMap.toMatrix' ((A.columns (c (j n))).inverse7 q).toLinearMap)
    (fun n => LinearMap.toMatrix' ((A.columns (c (j n))).inverse7 q).symm.toLinearMap)
  · intro r t
    simpa [LinearMap.toMatrix'_apply,ActualSelectionInput.coordinate,
      selectedOddMatrix,oddColumnKey] using B (oddColumnKey q 0 r t)
  · intro r t
    simpa [LinearMap.toMatrix'_apply,ActualSelectionInput.coordinate,
      selectedOddMatrix,oddColumnKey] using B (oddColumnKey q 1 r t)
  · exact Eventually.of_forall fun n => matrixEquiv_inverse ((A.columns (c (j n))).inverse7 q)

/-- Selected minimal columns: exact six and twenty-four dimensional
inverse maps, in the fixed original reading coordinates. -/
def selectedMinimalColumns {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t))) :
    ActualMinColumns where
  E6 := A.E6
  E7 := A.E7
  inverse6 q := matrixPairEquiv (selectedEvenMatrix b q 0) (selectedEvenMatrix b q 1)
    (selectedEven_inverse A b j B q)
  inverse7 q := matrixPairEquiv (selectedOddMatrix b q 0) (selectedOddMatrix b q 1)
    (selectedOdd_inverse A b j B q)

/-- Conjugate a literal physical step into the standard two-coordinate
basis. Its matrix is the actual planeMatrix, not a state Gram. -/
def planeEquivMatrix (E : Plane ≃L[ℂ] Plane) :
    (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  ((EuclideanSpace.equiv (Fin 2) ℂ).symm.trans (E.trans (EuclideanSpace.equiv (Fin 2) ℂ))).toLinearEquiv

theorem planeEquivMatrix_apply (E : Plane ≃L[ℂ] Plane) (r t : Fin 2) :
    LinearMap.toMatrix' (planeEquivMatrix E).toLinearMap r t = planeMatrix E.toContinuousLinearMap r t := by
  rw [LinearMap.toMatrix'_apply]
  simp [planeEquivMatrix,planeMatrix,EuclideanSpace.single]

theorem planeEquivMatrix_symm (E : Plane ≃L[ℂ] Plane) :
    planeEquivMatrix E.symm = (planeEquivMatrix E).symm := by rfl

def invTransportKey {m : ℕ} (q : ℕ) (r t : Fin 2) : SelectedCoordinate m :=
  .inr (.inr (.inr (.inl (q,1,r,t))))

def selectedTransportInverse {m : ℕ} (b : SelectedCoordinate m → ℂ) (q : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun r t => b (invTransportKey q r t)

theorem selectedTransport_inverse {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t))) (q : ℕ) :
    selectedTransportMatrix b q * selectedTransportInverse b q=1 ∧
      selectedTransportInverse b q * selectedTransportMatrix b q=1 := by
  apply inverse_pair_limit
    (fun n => LinearMap.toMatrix' (planeEquivMatrix (A.physical.B (j n) q)).toLinearMap)
    (fun n => LinearMap.toMatrix' (planeEquivMatrix (A.physical.B (j n) q)).symm.toLinearMap)
  · intro r t
    simpa [planeEquivMatrix_apply,planeMatrix,selectedTransportMatrix,transportKey,
      ActualSelectionInput.coordinate] using B (transportKey q r t)
  · intro r t
    simpa [← planeEquivMatrix_symm,planeEquivMatrix_apply,planeMatrix,
      selectedTransportInverse,invTransportKey,ActualSelectionInput.coordinate] using
      B (invTransportKey q r t)
  · exact Eventually.of_forall fun n => matrixEquiv_inverse (planeEquivMatrix (A.physical.B (j n) q))

end
end ChargeCalibration

#print axioms ChargeCalibration.selectedEven_inverse
#print axioms ChargeCalibration.selectedOdd_inverse
#print axioms ChargeCalibration.selectedTransport_inverse

namespace ChargeCalibration
open Filter Topology LatticeGap Matrix
open scoped BigOperators
noncomputable section

theorem matrix_vector_entry_limit {n : Type*} [Fintype n]
    (A : ℕ → Matrix n n ℂ) (A₀ : Matrix n n ℂ) (x : n → ℂ)
    (hA : ∀ r t, Tendsto (fun j => A j r t) atTop (𝓝 (A₀ r t))) (r : n) :
    Tendsto (fun j => (A j *ᵥ x) r) atTop (𝓝 ((A₀ *ᵥ x) r)) := by
  simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finset_sum _ fun t _ => (hA r t).mul tendsto_const_nhds

/-- The selected full minimal odd inverse columns restrict to the
actual selected two-current inverse map. This is the limit of the
original intertwining identity in the same fixed E7 frame. -/
theorem selected_current_intertwine {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t)))
    (q : ℕ) (μ α : Fin 4) (z : Plane) :
    (selectedMinimalColumns A b j B).inverse7 q (currentEmbed A.E7 μ α z) =
      ((L^(7/2:ℝ):ℝ):ℂ) • currentEmbed A.E7 μ α (planeMap (selectedTransportInverse b q) z) := by
  let x := currentEmbed A.E7 μ α z
  have hm : ∀ r t, Tendsto (fun n => LinearMap.toMatrix'
      ((A.columns (c (j n))).inverse7 q).toLinearMap r t) atTop
      (𝓝 (selectedOddMatrix b q 0 r t)) := by
    intro r t
    simpa [LinearMap.toMatrix'_apply,ActualSelectionInput.coordinate,oddColumnKey,
      selectedOddMatrix] using B (oddColumnKey q 0 r t)
  have hi : ∀ r t, Tendsto (fun n => planeMatrix
      (A.physical.B (j n) q).symm.toContinuousLinearMap r t) atTop
      (𝓝 (selectedTransportInverse b q r t)) := by
    intro r t
    simpa [planeMatrix,ActualSelectionInput.coordinate,invTransportKey,
      selectedTransportInverse] using B (invTransportKey q r t)
  have hB := plane_matrix_limit hi
  have hz : Tendsto (fun n => (A.physical.B (j n) q).symm z) atTop
      (𝓝 (planeMap (selectedTransportInverse b q) z)) := by
    exact (ContinuousLinearMap.apply ℂ z).continuous.tendsto _ |>.comp hB
  have he : Tendsto (fun n => ((L^(7/2:ℝ):ℝ):ℂ) •
      currentEmbed A.E7 μ α ((A.physical.B (j n) q).symm z)) atTop
      (𝓝 (((L^(7/2:ℝ):ℝ):ℂ) • currentEmbed A.E7 μ α (planeMap (selectedTransportInverse b q) z))) :=
    (((currentEmbed A.E7 μ α).continuous_of_finiteDimensional.tendsto _).comp hz).const_smul _
  ext r
  have h₁ := matrix_vector_entry_limit _ _ x hm r
  simp only [LinearMap.toMatrix'_mulVec] at h₁
  have h₂ := (continuous_apply r).tendsto _ |>.comp he
  have hsame : (fun n => ((L^(7/2:ℝ):ℝ):ℂ) •
        currentEmbed A.E7 μ α ((A.physical.B (j n) q).symm z)) =
      fun n => (A.columns (c (j n))).inverse7 q x := by
    funext n
    have h := A.physical.intertwine (j n) q μ α z
    rw [A.same_columns (j n),A.fixedRead7 (c (j n))] at h
    exact h.symm
  have h₂' : Tendsto (fun n => (A.columns (c (j n))).inverse7 q x r) atTop
      (𝓝 ((((L^(7/2:ℝ):ℝ):ℂ) • currentEmbed A.E7 μ α
        (planeMap (selectedTransportInverse b q) z)) r)) := by
    simpa only [Function.comp_apply,hsame] using h₂
  exact tendsto_nhds_unique h₁ h₂'

end
end ChargeCalibration

#print axioms ChargeCalibration.selected_current_intertwine
