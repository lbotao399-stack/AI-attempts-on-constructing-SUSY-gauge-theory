import PositiveMass.Variations

/-! Choose a derivative order from the labels alone. The estimate holds simultaneously for all periods up to the cutoff. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}

def Uniform (F H : ℕ → ℕ → Word → ℂ) : Prop :=
  ∃ r : Finset Label → ℕ, ∀ A : Finset Label, ∀ k : ℕ, ∀ M : ℝ, ∀ᶠ N in atTop,
    ∀ i ≤ N, ∀ w : Word, w.length ≤ k → (∀ p ∈ w, p.1 ∈ A) →
      (∀ p ∈ w, ∀ j ≤ r A, SchwartzMap.seminorm ℂ 0 j p.2 ≤ M) →
      ‖F i N w - H i N w‖ ≤ tolerance N

theorem uniform_of_rows (hp : passes D X)
    (h : ∀ i N n B k w, goodStep D X i N n B k (tolerance N) (tr.m i N) →
      w ∈ rows n B k → ‖F i N w - H i N w‖ ≤ tolerance N) :
    Uniform F H := by
  choose r b hb using finite_labels
  refine ⟨r,?_⟩
  intro A k M
  obtain ⟨j,hj⟩ := exists_nat_gt M
  let B := max j (b A)
  have hB : M ≤ (B : ℝ) := hj.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  filter_upwards [eventually_ge_atTop (r A),eventually_ge_atTop B,eventually_ge_atTop k]
    with N hr hn hk i hi w hw ha hf
  refine h i N _ _ _ w (hp i N i hi _ hr _ hn _ hk) ⟨hw,?_⟩
  intro p hp'
  exact ⟨hull_mono (hb A _ (ha p hp')) (le_max_right _ _),
    fun l hl => (hf p hp' l hl).trans hB⟩

theorem passes.raw (hp : passes D X) :
    Uniform (wordVal (carry D) D.z) (wordVal D.R D.z) :=
  uniform_of_rows hp fun _ _ _ _ _ _ h => plain_fixed h.1

theorem passes.tied (hp : passes D X) :
    Uniform (wordVal (carry D) (tiedScalar (carry D) D)) (wordVal D.R D.z) :=
  uniform_of_rows hp fun _ _ _ _ _ _ h => plain_tied h.1

theorem passes.ordered (hp : passes D X) :
    Uniform (wordO (carry X) X.z) (wordO X.R X.z) :=
  uniform_of_rows hp fun _ _ _ _ _ _ h => order_fixed h.2

theorem passes.adjusted (hp : passes D X) :
    Uniform (wordO (carry X) (follow X)) (wordO X.R X.z) :=
  uniform_of_rows hp fun _ _ _ _ _ _ h => order_tied h.2

theorem centred_plain (hp : passes D.mean (withMeans X)) :
    Uniform (Xi.corrA (carry D)) (Xi.corrA D.R) :=
  uniform_of_rows hp fun _ _ _ _ _ _ h hw => (correlations h hw).1

theorem centred_ordered (hp : passes D.mean (withMeans X)) :
    Uniform (corrAO (carry X)) (corrAO X.R) :=
  uniform_of_rows hp fun _ _ _ _ _ _ h hw => (correlations h hw).2

#print axioms PositiveMass.Uniform
#print axioms PositiveMass.uniform_of_rows
#print axioms PositiveMass.passes.raw
#print axioms PositiveMass.passes.tied
#print axioms PositiveMass.passes.ordered
#print axioms PositiveMass.passes.adjusted
#print axioms PositiveMass.centred_plain
#print axioms PositiveMass.centred_ordered

end PositiveMass
end
