import TargetBilinearContacts.Array

/-! A one-sided bound on a literal near-diagonal scalar suffices for the weighted centered response. Its radius is fixed before the cutoff is removed. -/

namespace TargetBilinearContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
variable {Z : Matrix Paper.Field Paper.Field ℂ}
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
variable {h : ℝ}
theorem local_panel (A : OneArray c p n b e) (hc : IsCutoff c) {i : ℕ} (hp : 0 < p i)
    (hh : 0 < h) (hb : ∀ (X : RawArray p n A.Z) ι, IsBare X A.mix ι → X.Bounded c b)
    (B : ℕ → ℝ)
    (recovery : ∀ᶠ j in atTop, ∃ r : Bool → ℂ,
      (∀ k, ∑ u, r u * A.Z i j (.bilinear u) (.bilinear k) = 1) ∧
        size (p i / n i j) r ≤ B j)
    (hv : ∀ᶠ j in atTop, 1 ≤ B j ∧ (Fintype.card (Paper.Lattice (n i j)) : ℝ) ≤ (B j)^2)
    (local_bound : ∀ᶠ j in atTop,
      (literal (n i j) (p i / n i j) (b i j) c hc (mask hp hh)).re ≤ (B j)^2)
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)]
    (x : ∀ j, ι j → Paper.Lattice (n i j)) (α : ∀ j, ι j → Fin 4)
    (y : ∀ j, ι j → Paper.Lattice (n i j)) (ρ σ t : ∀ j, ι j → Fin 4)
    (w : ∀ j, ι j → ℂ) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (d : ∀ᶠ j in atTop, ∀ l, w j l ≠ 0 → 1 + m j * 2 < separation (y j l) (x j l))
    (K : ℝ) (k : ℕ) (cost : ∀ᶠ j in atTop, (∑ l, ‖w j l‖) *
      TargetWardResponse.total (b i j) 0 (B j) ≤ K * (m j : ℝ)^k) (s : ℕ) :
    Tendsto (fun j => (m j : ℝ)^s * ‖expectation (b i j) c
      (panel (x j) (α j) (y j) (ρ j) (σ j) (t j) (w j) (b i j) hc)‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,f⟩ := at_scale A hc hp hh hb
  refine panel_limit (n := n i) (b i) hc x α y ρ σ t w m hm d ((3+C)*K) k ?_ s
  filter_upwards [f, recovery, hv, local_bound, cost] with j gj rj vj tj kj
  obtain ⟨r,hr,mr⟩ := rj
  have a := (gj r (B j) hr vj.1 vj.2 mr).1 tj
  have z := (total_mono (b i j) 0 a).trans (total_scale (b i j) (B j) C hC)
  refine (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ ∑ l, ‖w j l‖)).trans ?_
  rw [mul_left_comm, mul_assoc (3+C) K]
  exact mul_le_mul_of_nonneg_left kj (by positivity)

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.local_panel
