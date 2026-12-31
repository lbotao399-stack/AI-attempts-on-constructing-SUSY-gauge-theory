import PairedWords.Expansion
import PairedWords.ReadDensity

/-! At the observing level the two starts use a single unmarked state, the same scalar and partition coefficients, and one common law. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {I J S X Ω : Type}
variable [Fintype J] [NormedAddCommGroup X] [NormedSpace ℂ X] [MeasurableSpace Ω]
variable {A B : Matrix I I ℂ} {Z : ℂ} {d : ℕ} {M ε : ℝ}

structure StartPair (A B : Matrix I I ℂ) (Z : ℂ) (d : ℕ) (M ε : ℝ) (J S X Ω : Type)
    [Fintype J] [NormedAddCommGroup X] [NormedSpace ℂ X] [MeasurableSpace Ω] where
  ν : Measure Ω
  p : Ω → ℝ
  law : Density ν p
  l : I → I → J → List S
  b : I → I → Ω → J → X →L[ℂ] ℂ
  first : Ω → S → Column X
  next : Ω → S → Column X
  ket : Ω → X
  price : ∀ x y, ∀ᵐ w ∂ν, ∑ j, ‖b x y w j‖ ≤ M
  terms : ∀ x y j, (l x y j).length ≤ d
  size : ∀ᵐ w ∂ν, ‖ket w‖ ≤ M
  arrays : ∀ᵐ w ∂ν, ∀ s, Within M (M * ε) (first w s) (next w s)
  first_meas : ∀ x y, AEStronglyMeasurable
    (fun w => coefficient (l x y) (b x y w) (first w) (ket w)) ν
  next_meas : ∀ x y, AEStronglyMeasurable
    (fun w => coefficient (l x y) (b x y w) (next w) (ket w)) ν
  microscopic : ∀ x y, A x y / Z =
    historyIntegral ν p (fun w => coefficient (l x y) (b x y w) (first w) (ket w))
  retained : ∀ x y, B x y / Z =
    historyIntegral ν p (fun w => coefficient (l x y) (b x y w) (next w) (ket w))

theorem StartPair.equal_law (P : StartPair A B Z d M ε J S X Ω)
    (hM : 1 ≤ M) (he : 0 ≤ ε) (x y : I) :
    ‖A x y / Z - B x y / Z‖ ≤ startBound M d * ε := by
  have h₁ : 0 ≤ M := by linarith
  rw [P.microscopic,P.retained]
  have hb := (DrawPair.same P.law).integrate (P.first_meas x y) (P.next_meas x y)
    (show 0 ≤ M * (M^d * M) by positivity)
    (r := startBound M d * ε)
  rw [zero_mul,zero_add] at hb
  apply hb
  filter_upwards [P.arrays,P.size,P.price x y] with w ha hk hp
  refine WithExpansion.estimate ?_ hM he
  exact ⟨X,J,S,inferInstance,inferInstance,inferInstance,P.l x y,P.b x y w,P.first w,
    P.next w,P.ket w,P.terms x y,hp,ha,hk,rfl,rfl⟩

theorem StartPair.bound (P : StartPair A B Z d M ε J S X Ω)
    (hM : 1 ≤ M) (he : 0 ≤ ε) (hZ : Z ≠ 0) (x y : I) :
    ‖A x y - B x y‖ ≤ (startBound M d * ε) * ‖Z‖ := by
  have he' := P.equal_law hM he x y
  rwa [← sub_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr hZ)] at he'

#print axioms PairedWords.StartPair
#print axioms PairedWords.StartPair.equal_law
#print axioms PairedWords.StartPair.bound

end PairedWords
end
