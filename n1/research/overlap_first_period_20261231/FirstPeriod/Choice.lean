import FirstPeriod.Model
import FirstPeriod.Restore
import SlopeSelection.Choice

/-! The original ratio, the vacuum and the energy share both subsequences and the same parameter. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

theorem choose_six (lat : Energy.Lattices fam j l) (hK : 0 < K)
    (S : Energy.Disk fam) (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi)
    {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Six S l K C₁)
    {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ) :
    ∃ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) ∧
      ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
        Energy.Choice ((fam.tr δ).sub p c hp hc) ∧
        BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc)
          (fun i N => S.w δ (p i) (c N)) := by
  obtain ⟨G, good, g⟩ := model_facts lat hK h0 hI form est
  obtain ⟨c,q,hc,hq,H,r,e,h⟩ := SlopeSelection.selection g
  have vol : volume (inner fam C₁) ≠ 0 := core_pos g
  have sub : inner fam C₁ ⊆ (Energy.cut fam h0 (Recon.room h0 hI)).I :=
    Icc_subset_Icc le_rfl (sub_le_self _ h0.le)
  haveI : NeBot (ae (volume.restrict (inner fam C₁))) :=
    ae_neBot.2 fun a => vol (Measure.restrict_eq_zero.1 a)
  have a : ∀ᵐ x ∂volume.restrict (inner fam C₁), x ∈ inner fam C₁ := ae_restrict_mem measurableSet_Icc
  obtain ⟨x,hx,hQ,hx',m,t,z,hz,B,b⟩ :=
    (a.and ((ae_restrict_of_ae_restrict_of_subset sub (ae_all_iff.2 cond)).and h)).exists
  have hd := strict_period (Nat.mul_pos lat.pos hK)
  let p := (fun i => i*(l*K)) ∘ q ∘ z
  have hp : StrictMono p := hd.comp (hq.comp hz)
  refine ⟨x,sub hx,hQ,p,c,hp,hc,?_⟩
  apply restore S x hp hc (H := H ∘ q ∘ z) (r := r ∘ q ∘ z) (e := e ∘ q ∘ z) _
    (t.comp hz.tendsto_atTop) b
  intro i
  exact Energy.model_at S (k := l*K) (K := K) (C₁ := C₁) hx'
    (original_at good hc (m (q (z i))).1)

end FirstPeriod

#print axioms FirstPeriod.choose_six
