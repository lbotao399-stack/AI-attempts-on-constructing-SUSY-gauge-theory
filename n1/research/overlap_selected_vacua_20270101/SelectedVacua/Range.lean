import SelectedVacua.Trajectory
import SelectedVacua.Pressure

/-! The test covers any stated pressure floor. The existential witness in the old pressure assumptions suffices for strictly positive measure. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open VacuumShare PressureRatio LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {j l K : ℕ} {C₁ : ℝ} {zero : Bool}
  {S : Disk fam} {Q : ℕ → ℝ → Prop}

def RangeAt (fam : CouplingFamily) (C₁ : ℝ) (Q : ℕ → ℝ → Prop) (zero : Bool) (η : ℝ) : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ window fam C₁ ∧ η ≤ volume.real E ∧
    ∀ x ∈ E, (∀ n, Q n x) ∧ Carries (fam.tr x) zero

structure Covered (S : Disk fam) (l K : ℕ) (C₁ : ℝ) (Q : ℕ → ℝ → Prop) (zero : Bool) : Prop where
  positive : ∃ η : ℝ, 0 < η ∧ RangeAt fam C₁ Q zero η
  lower : ∀ u, FiveAt S l K C₁ u → ∀ η, RawFloor fam (l*K) C₁ u η → RangeAt fam C₁ Q zero η

theorem cover (lat : Lattices fam j l) (hK : 0 < K) (S : Disk fam) (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureFive S l K C₁)
    (cond : ∀ n, ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
        Energy.Choice ((fam.tr δ).sub p c hp hc) →
        VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
        Carries (fam.tr δ) zero) : Covered S l K C₁ Q zero := by
  suffices h : ∀ u, FiveAt S l K C₁ u → ∀ η, RawFloor fam (l*K) C₁ u η → RangeAt fam C₁ Q zero η by
    obtain ⟨u,a⟩ := est
    obtain ⟨η,e,g⟩ := a.comparison.2
    exact ⟨⟨η,e,h u a _ g⟩,h⟩
  intro u a η lwr
  obtain ⟨E,m,b,s,w⟩ :=
    pressure_set lat hK S h0 hI a.size a.comparison lwr a.floor a.shift a.sign cond
  refine ⟨E,m,s,b,?_⟩
  intro δ hδ
  obtain ⟨hx,z,p,c,hp,hc,ch,v⟩ := w δ hδ
  exact ⟨z,rest δ hx z p c hp hc ch v⟩

theorem Covered.exists_coupling (h : Covered S l K C₁ Q zero) :
    ∃ x ∈ window fam C₁, (∀ n, Q n x) ∧ Carries (fam.tr x) zero := by
  obtain ⟨η,p,E,_,s,w,a⟩ := h.positive
  have ne : E.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e => by
    have b := p.trans_le w
    rw [e,measureReal_empty] at b
    exact (lt_irrefl _ b)
  obtain ⟨x,hx⟩ := ne
  exact ⟨x,s hx,a x hx⟩

theorem Covered.existence (h : Covered S l K C₁ Q zero) : LatticeGap.Existence := by
  obtain ⟨_,_,_,a⟩ := h.exists_coupling
  exact a.existence

end SelectedVacua

#print axioms SelectedVacua.cover
#print axioms SelectedVacua.Covered.exists_coupling
#print axioms SelectedVacua.Covered.existence
