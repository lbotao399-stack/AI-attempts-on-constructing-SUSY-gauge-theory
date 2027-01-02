import ExactContacts.EnergySecant

/-!
# An exact derivative-free criterion for the repository vacuum-energy choice
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {ε : ℝ}

open LatticeDag.Energy

def sampled (tr : Trajectory) (t : ℕ → ℕ → ℝ) : Prop :=
  (∀ᶠ i in atTop, ∃ r > 0, Tendsto (fun N => ratio (tr.size i N) (tr.β i N)) atTop (𝓝 r)) ∧
    ∃ e : ℕ → ℝ, (∀ᶠ i in atTop, Tendsto (fun N => estimate tr i N (t i N)) atTop (𝓝 (e i))) ∧
      Tendsto e atTop (𝓝 0)

theorem sampled_iff (tr : Trajectory) (t : ℕ → ℕ → ℝ)
    (p : ∀ i, Tendsto (fun j => estimate tr i j (t i j) - energy tr i j) atTop (𝓝 0)) :
    sampled tr t ↔ Choice tr := by
  constructor
  · rintro ⟨r,e,a,k⟩
    exact ⟨r,e,a.mono (fun i v => (same_limit (p i) _).mp v),k⟩
  intro h
  obtain ⟨e,a,k⟩ := h.energy
  exact ⟨h.ratio,e,a.mono (fun i v => (same_limit (p i) _).mpr v),k⟩

theorem physical_choice (F : CouplingFamily) (R : ℕ → ℝ) :
    ∃ (s : ℕ → ℕ) (k : StrictMono s), ∀ᵐ x ∂volume.restrict F.I,
      ∀ (p : ℕ → ℕ) (b : StrictMono p) (t : ℕ → ℕ → ℝ),
      let tr := (F.tr x).sub p s b k
      (∀ i, ∀ᶠ j in atTop, t i j ≠ 0 ∧ |t i j| ≤ |R j| / (tr.size i j:ℝ)^4) →
        (sampled tr t ↔ Choice tr) := by
  obtain ⟨s,k,w⟩ := energy_window F R
  refine ⟨s,k,?_⟩
  filter_upwards [w] with x m
  intro p b t tr u
  exact sampled_iff tr t fun i => (estimates (F.tr x) (p i) s (t:=t i) (m (p i)) (u i)).1

end TiltLaw

end ExactContacts.Curvature
