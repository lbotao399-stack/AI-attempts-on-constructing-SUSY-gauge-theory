import SlopeSelection.Vacuum

/-! Impose the original countable conditions. The smaller interval has
positive measure and lies inside the original cut. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

variable {fam : CouplingFamily} {S : Energy.Disk fam} {j l K : ℕ} {C₁ : ℝ}

theorem choose_lattice (lat : Energy.Lattices fam j l) (hK : 0 < K)
    (S : Energy.Disk fam) (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi)
    {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Seven S l K C₁)
    {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ) :
    ∃ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) ∧
      ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
        Energy.Choice ((fam.tr δ).sub p c hp hc) ∧
        BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc)
          (fun i N => S.w δ (p i) (c N)) := by
  obtain ⟨vol,c,q,hc,hq,H,r,e,h⟩ := lattice_limits lat hK S h0 hI form est
  have sub : inner fam C₁ ⊆ (Energy.cut fam h0 (Recon.room h0 hI)).I :=
    Icc_subset_Icc le_rfl (sub_le_self _ h0.le)
  haveI : NeBot (ae (volume.restrict (inner fam C₁))) :=
    ae_neBot.2 fun a => vol (Measure.restrict_eq_zero.1 a)
  have a : ∀ᵐ x ∂volume.restrict (inner fam C₁), x ∈ inner fam C₁ := ae_restrict_mem measurableSet_Icc
  obtain ⟨x,hx,hQ,_,m,t,z,hz,B,b⟩ :=
    (a.and ((ae_restrict_of_ae_restrict_of_subset sub (ae_all_iff.2 cond)).and h)).exists
  refine ⟨x,sub hx,hQ,q ∘ z,c,hq.comp hz,hc,?_⟩
  exact endpoints S x (hq.comp hz) hc (H := H) (r := r) (e := e) (fun i => (m i).1)
    (t.comp hz.tendsto_atTop) b

end SlopeSelection

#print axioms SlopeSelection.choose_lattice
