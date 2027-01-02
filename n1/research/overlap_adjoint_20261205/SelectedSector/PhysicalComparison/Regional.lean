import PhysicalComparison.Previous

/-! Sum on a prescribed set of plaquettes. Neither the right hand side nor its coefficient contains the full torus volume. The Young parameter is free. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor anchorInjective)
open ActualRepairCompatiblePair851 (fineCenter)
open AxialSupply (Box lift site curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m] {P W : ℕ} (R : ℕ)
    (hl : 0 < l) (h : P ≤ W*l)
local notation "root" => fineCenter l hl (n:=l*m) rfl
local notation "Faces" => ActualOldRawPatchFace432 (lift R (p:=P))
variable (U : Config (l*m)) (C : ℝ)
local notation "gain" => (C*((W:ℝ)^4*6))
variable (s : Finset (Plaquette m))
variable (V Q : Config m)
open TreeSlice (noise)

def energy {n : ℕ} [NeZero n] (A : Config n) (t : Finset (Plaquette n)) :=
  ∑ p ∈ t, TreeSlice.curvature A p ^ 2

def fluctuation (V Q : Config m) (t : Finset (Link m)) :=
  ∑ e ∈ t, TreeSlice.noise V Q e ^ 2

include h in
theorem local_squares :
    ∑ q ∈ s, term R hl U C P q ^ 2 ≤ gain^2 * energy U (previous R hl s P) := by
  refine (Finset.sum_le_sum (fun q (_ : q ∈ s) => single R hl h U C q)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (local_overlap R hl h s (fun p => TreeSlice.curvature U p ^ 2) (fun _ => sq_nonneg _))
    (by positivity : 0 ≤ C^2 * ((W:ℝ)^4 * 6))).trans (le_of_eq ?_)
  unfold energy
  ring

theorem young (x y : ℝ) {ε : ℝ} (he : 0 < ε) :
    (x+y)^2 ≤ (1+ε) * y^2 + (1+ε⁻¹) * x^2 := by
  apply le_of_mul_le_mul_left _ he
  field_simp
  nlinarith only [sq_nonneg (x-ε*y)]

include h in
theorem region_square {ε : ℝ} (he : 0 < ε)
    (hp : ∀ q ∈ s, TreeSlice.curvature V q ≤ perimeter (TreeSlice.noise V Q) q + term R hl U C P q) :
    energy V s ≤ (1+ε) * gain^2 * energy U (previous R hl s P) +
      (1+ε⁻¹) * 24 * fluctuation V Q (bonds s) := by
  refine (Finset.sum_le_sum (fun q (hq : q ∈ s) => (pow_le_pow_left₀
    (show 0 ≤ TreeSlice.curvature V q from Real.sqrt_nonneg _) (hp q hq) 2).trans
    (young _ _ he))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mul_assoc,mul_assoc _ 24]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (local_squares R hl h U C s) (by positivity))
    (mul_le_mul_of_nonneg_left (localized s (TreeSlice.noise V Q)) (by positivity))

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.energy
#print axioms XuGap.PhysicalComparison.fluctuation
#print axioms XuGap.PhysicalComparison.local_squares
#print axioms XuGap.PhysicalComparison.young
#print axioms XuGap.PhysicalComparison.region_square
