import SlopeSelection.Common
import SlopeSelection.Seven

/-! The physical version uses the original lattice vacuum, magnetic
partition function, energy and scalar. Both sequences precede the coupling. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

variable {fam : CouplingFamily} {S : Energy.Disk fam} {j l K : ℕ} {C₁ : ℝ}

def inner (fam : CouplingFamily) (C₁ : ℝ) := Icc (fam.lo+C₁) (fam.hi-C₁)

theorem lattice_limits (lat : Energy.Lattices fam j l) (hK : 0 < K)
    (S : Energy.Disk fam) (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi)
    {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Seven S l K C₁) :
    volume (inner fam C₁) ≠ 0 ∧
    ∃ (c q : ℕ → ℕ), StrictMono c ∧ StrictMono q ∧ ∃ H r e : ℕ → ℝ → ℝ,
      ∀ᵐ x ∂volume.restrict (inner fam C₁),
        x ∈ Ioo fam.lo fam.hi ∧
        (∀ i, Energy.LimitsAt S x i c (H i x) (r i x) (e i x) ∧ r i x ≤ 1) ∧
        Tendsto (fun n => e (q n) x) atTop (𝓝 0) ∧
        ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ B, ∀ n, H (q (t n)) x ≤ B := by
  have g := lattice_facts lat hK h0 hI form est
  obtain ⟨c,q,hc,hq,H,r,e,y⟩ := selection g
  refine ⟨core_pos g,c,q,hc,hq,H,r,e,?_⟩
  exact y.mono fun x h => ⟨h.1,
    fun i => ⟨Energy.model_at S (k := l*K) (K := K) (C₁ := C₁) h.1 (h.2.1 i).1,
      (h.2.1 i).2⟩, h.2.2⟩

end SlopeSelection

#print axioms SlopeSelection.lattice_limits
