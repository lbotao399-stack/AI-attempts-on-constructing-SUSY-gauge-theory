import SelectedSector.FaceIntegral

/-! For each finite Gram kernel split the two integrations before
any bound on the signed exit channels. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {h : Y → ℂ} {A B : Y → X}

omit [SecondCountableTopology X] in
theorem face_factor {ι : Type} [Fintype ι] (v : ι → C(X, ℝ)) {f : C(X × X, ℝ)}
    (hf : ∀ x y, f (x,y) = ∑ i, v i x * v i y)
    (hi : Integrable h μ) (ha : Measurable A) (hb : Measurable B) :
    facePairing μ h A B f =
      ∑ i, conj (∫ x, (v i (A x) : ℂ) * h x ∂μ) * (∫ y, (v i (B y) : ℂ) * h y ∂μ) := by
  let g (i : ι) (x : Y) := conj ((v i (A x) : ℂ) * h x)
  let k (i : ι) (y : Y) := (v i (B y) : ℂ) * h y
  have gi (i : ι) : Integrable (g i) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (face_integrable hi ha (v i))
  have ki (i : ι) : Integrable (k i) μ := face_integrable hi hb (v i)
  have eq : facePairing μ h A B f =
      ∫ p : Y × Y, ∑ i, g i p.1 * k i p.2 ∂μ.prod μ := by
    apply integral_congr_ae
    filter_upwards with p
    simp only [hf,Complex.ofReal_sum,Finset.sum_mul,Complex.ofReal_mul,g,k,map_mul,Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eq,integral_finset_sum _ (fun i _ => (gi i).mul_prod (ki i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_prod_mul]
  dsimp only [g,k]
  rw [integral_conj]

#print axioms XuGap.SelectedSector.face_factor
end XuGap.SelectedSector
