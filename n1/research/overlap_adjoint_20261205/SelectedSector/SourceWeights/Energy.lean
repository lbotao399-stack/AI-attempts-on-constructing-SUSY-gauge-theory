import SourceWeights.Prime

/-! A common rate and amplitude for both components of the primed coarse vector. Its derivative estimates use the actual direct coefficient and the full signed transport. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

open AxialCopies (Geometry Terms Admitted Bonds Squares entries)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential rows oriented)
variable {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r₀ w : ℝ} {h i : H}
    {e : Link m} {q q' : Plaquette (l*m)} {c : Fin 3} {j : Fin 2}
    {X : E → Data H (l*m) m} {Z : ℝ}

open ActualNativeCurvatureChord851 (chord)
open PatchGap (word projectionCost projection_nn)
variable {p₀ p₁ : Plaquette m} {path : List (Link m × Bool)}
    (orient : AxialCopies.traversal (oriented p₀) path)
    (nn : 0 ≤ δ) (small : δ ≤ k*t) (clear : anchor p₀.1 ∉ AxialCopies.bad V δ)

variable {σ β : ℝ} {O : Output m}
    (hδ : 0 < δ) (hσ : 0 < σ) (out : Proper O l ρ Z)

variable (room : Safe V δ (O.base p₀) (↑(cut/l) + 1))

def energyPrice (N P : ℕ) (ρ Z k : ℝ) :=
  max (Z * size k) (charge N P ρ * (3*Z) * size k)

theorem energyPrice_nn (hz : 0 ≤ Z) (N P : ℕ) (ρ k : ℝ) : 0 ≤ energyPrice N P ρ Z k :=
  (mul_nonneg hz (zero_le_one.trans (size_one k))).trans (le_max_left _ _)

variable (pay : Real.sqrt O.direct ≤ Z)

include ht lt hw le nn small hρ out room pay in
theorem energy_jet (N : ℕ) (j : Fin 2) (c : Fin 3) :
    priced N (0:E) (primeRate N P W*tau P o (O.base p₀)) (t*energyPrice N P ρ Z k)
      (fun v => O.energy cut (left L V t v) (p₀,j) c) := by
  have hz := (Real.sqrt_nonneg _).trans pay
  have a := zero_le_one.trans (size_one k)
  by_cases e : j = 0
  · simp only [Output.energy,e,if_true]
    have direct := WindowJets.scalar (Real.sqrt O.direct)
      (show ‖Real.sqrt O.direct‖ ≤ Z by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact pay)
      (word_jet ht lt hw le (out.loop p₀) nn small (initial_good out room) N c)
    exact KernelJets.relax direct (mul_nonneg (coarseRate_nn hw _ _) tau_nn)
      (mul_le_mul_of_nonneg_right (coarse_le hw N P) tau_nn) (mul_nonneg ht (mul_nonneg hz a))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
  simp only [Output.energy,e,if_false]
  exact KernelJets.relax (prime_jet ht lt hw le hρ nn small out room N c)
    (mul_nonneg (primeRate_nn hw _ _) tau_nn) le_rfl
    (mul_nonneg ht (mul_nonneg (mul_nonneg (charge_nn hρ N P) (by positivity)) a))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.energyPrice
#print axioms XuGap.SourceWeights.energyPrice_nn
#print axioms XuGap.SourceWeights.energy_jet
