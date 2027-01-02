import InteriorJets.Domination

/-! Differentiate in a held direction on one chart, with the original score, ratio and owner factors fixed. Both the value and derivative have the scalar integrable majorant. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open GroupedPaths Guarded
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr J : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype χ]
local instance jetLineSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (old : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord old) d x ratio score chart)

open Filter Topology
variable (mo : MeasuredOwners V1 chart ratio score)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (f : chart → E → ℂ) (df : ∀ z, ContDiff ℝ N (f z))
    (mf : ∀ u, Measurable (fun z => f z u))
variable {n : ℕ} (u : E) (v : Fin (n+1) → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hn : n < N)
    (nn : 0 ≤ B₀)
    (bd : ∀ᶠ w in 𝓝 u, ∀ z k, k ≤ N → ‖iteratedFDeriv ℝ k (f z) w‖ ≤ B₀)

include df hn in
omit [Fintype Y] in
theorem selected_derivative (z : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun a => selected G1 V1 β Q ratio score chart
      (fun y => iteratedFDeriv ℝ n (f y) (u + a • v 0) (Fin.tail v)) z)
      (selected G1 V1 β Q ratio score chart
        (fun y => iteratedFDeriv ℝ (n+1) (f y) (u + s • v 0) v) z) s := by
  by_cases hz : z ∈ chart
  · have e := (line u v _ (df ⟨z,hz⟩) hn s).const_mul
      (selected G1 V1 β Q ratio score chart (fun _ => 1) z)
    rw [selected_value G1 V1 _ hz]
    convert! e using 1
    funext a
    exact selected_value G1 V1 _ hz
  · simp only [selected_zero G1 V1 _ hz]
    exact hasDerivAt_const _ _

include nn in
omit [Fintype Y] in
theorem selected_domination (h : chart → ℂ) (cost : ∀ z, ‖h z‖ ≤ B₀) (y : ι → ℝ) :
    ‖selected G1 V1 β Q ratio score chart h y‖ ≤
      ‖selected G1 V1 β Q ratio score chart (fun _ => 1) y‖ * B₀ := by
  by_cases hy : y ∈ chart
  · rw [selected_value G1 V1 h hy,norm_mul]
    exact mul_le_mul_of_nonneg_left (cost _) (norm_nonneg _)
  rw [selected_zero G1 V1 h hy,norm_zero]
  exact mul_nonneg (norm_nonneg _) nn

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.selected_derivative
#print axioms XuGap.InteriorJets.selected_domination
