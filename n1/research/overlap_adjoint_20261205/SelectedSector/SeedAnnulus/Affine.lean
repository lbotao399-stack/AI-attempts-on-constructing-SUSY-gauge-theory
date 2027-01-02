import SeedAnnulus.Segment

/-! Match a selected affine registration to its physical scalar without assuming an assembled square or a first-order bound on the true shifted row. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851
  ActualPhysicalRowPointwisePrice851 ActualPhysicalRowsBuild851
  ActualNativeCurvatureChord851 ActualOwnerEnergyBinding851 ActualCompulsoryOwnerFinal851
open scoped Matrix
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    (D : Rows F B C K)
open ActualPhysicalCarryPrice851 ActualNativeReserveFromCarry851
  ActualNativeOwnerRawReserve851 ActualNativeCoarseReserve851
variable {L u ε δ : ℝ}
open SeedBudget
variable {Y : Type} (fine : F → Y) (noise : B → Y) (own : Y → Bool)
    {W : ℝ} (h : Caps X L)
variable {A : Type} [Fintype A] (anchor : A → Y) (selected : A → Bool) (cur : A → ℝ)
    {w r σ : ℝ} (s : Sizes X W L)
    (hf : ∀ p ∈ rawOwned own fine, chord (X.fineGroup p) ≤ X.t ∧ X.eval.mask p = true)
    (hb : ∀ b ∈ rawOwned own noise, chord (X.noiseGroup b) ≤ 2*(W*X.t))

structure Interpolation (w L : ℝ) where
  index : A → InputRow F B
  slope : A → ℝ
  affine : A → ℝ
  injective : Set.InjOn index (selectedAt own anchor selected)
  same : ∀ j ∈ selectedAt own anchor selected, parent fine noise (index j) = anchor j
  value : ∀ j ∈ selectedAt own anchor selected,
    cur j = Real.sqrt w*(affine j - pull X.eval (index j))
  path : ∀ j ∈ selectedAt own anchor selected,
    Segment (eAll X.eval (index j)) (slope j) (L^2*X.t^2)
  drift : ∀ j ∈ selectedAt own anchor selected, |slope j-affine j| ≤ L^2*X.t^2

def matching (h : Caps X L) (s : Sizes X W L)
    (hf : ∀ p ∈ rawOwned own fine, chord (X.fineGroup p) ≤ X.t ∧ X.eval.mask p = true)
    (hb : ∀ b ∈ rawOwned own noise, chord (X.noiseGroup b) ≤ 2*(W*X.t))
    (a : Interpolation X fine noise own anchor selected cur w L) :
    Match X.eval own fine noise anchor selected cur w (2*L^2) X.t where
  index := a.index
  affine := a.affine
  inj := a.injective
  same := a.same
  value := a.value
  trueCap := by
    intro j hj
    apply true_shift X fine noise own h s hf hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [a.same j hj]
      exact (Finset.mem_filter.mp hj).2.1⟩
  error := fun j hj => biased (a.path j hj) (a.drift j hj)

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.Interpolation
#print axioms XuGap.SeedAnnulus.matching
