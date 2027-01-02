import LatticeDag.Bounds

/-! The time-plane statement at one period extracted from the original mass-zero hypothesis. Finite coefficient sets may depend on that period. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {i N : ℕ}

def positivePlane (D : Notes tr) (i : ℕ) : Prop :=
  ∀ δ > (0:ℝ), ∀ n : ℕ, ∀ w : Fin n → Word,
    (∀ s, (∀ p ∈ w s, p.1 ∈ D.G) ∧ Inside tr i δ (w s) ∧
      (∀ p ∈ w s, ∀ x ∈ tsupport p.2, δ ≤ x 0) ∧ (w s).Pairwise (Sep δ)) →
    ∀ c : Fin n → ℂ, ∀ η > (0:ℝ), ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧
      ‖∑ s, ∑ s', star (c s) * c s' *
        wordVal D.R D.z i N (reflW D.θ 0 (w s) ++ w s') - t‖ ≤ η

theorem positivePlane_of_reflection (p : ReflectionPositive D) :
    ∀ᶠ i in atTop, positivePlane D i := p.mono fun _ h => h 0

variable {ι : Type*} [Fintype ι]

def halfLine (D : Notes tr) (i N : ℕ) (w : ι → Word) (c : ι → ℂ) :=
  (∑ s, ∑ s', star (c s) * c s' *
    wordVal D.R D.z i N (reflW D.θ 0 (w s) ++ w s')).re

theorem positivePlane.test (p : positivePlane D i) {δ η : ℝ} (hd : 0 < δ)
    (w : ι → Word) (c : ι → ℂ)
    (hw : ∀ s, (∀ z ∈ w s, z.1 ∈ D.G) ∧ Inside tr i δ (w s) ∧
      (∀ z ∈ w s, ∀ x ∈ tsupport z.2, δ ≤ x 0) ∧ (w s).Pairwise (Sep δ))
    (he : 0 < η) : ∀ᶠ N in atTop, -η ≤ halfLine D i N w c := by
  let e := (Fintype.equivFin ι).symm
  filter_upwards [p δ hd _ (w ∘ e) (fun s => hw _) (c ∘ e) η he] with N a
  obtain ⟨t,ht,h⟩ := a
  let f (s s' : ι) := star (c s) * c s' *
    wordVal D.R D.z i N (reflW D.θ 0 (w s) ++ w s')
  change ‖(∑ s, ∑ s', f (e s) (e s')) - (t:ℂ)‖ ≤ η at h
  simp_rw [fun s => e.sum_comp (f (e s)),e.sum_comp (fun s => ∑ s', f s s')] at h
  have b := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at b
  exact b.1.trans (sub_le_self _ ht)

#print axioms XuGap.SelectedSector.positivePlane
#print axioms XuGap.SelectedSector.positivePlane_of_reflection
#print axioms XuGap.SelectedSector.halfLine
#print axioms XuGap.SelectedSector.positivePlane.test
end XuGap.SelectedSector
