import SelectedVacua.Range

/-! Allow rejected couplings of positive outer measure. Only the union of rejections on the physical window is charged. No measurable choice of the remaining fields is used. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open VacuumShare PressureRatio LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {j l K : ℕ} {C₁ : ℝ} {zero : Bool}
  {S : Disk fam} {Q : ℕ → ℝ → Prop}
open scoped ENNReal

def Rejected (fam : CouplingFamily) (C₁ : ℝ) (Q : ℕ → ℝ → Prop) : Set ℝ :=
  {x ∈ window fam C₁ | ¬ ∀ n, Q n x}

def Budget (S : Disk fam) (l K : ℕ) (C₁ : ℝ) (Q : ℕ → ℝ → Prop) : Prop :=
  ∃ u, FiveAt S l K C₁ u ∧ ∃ η, RawFloor fam (l*K) C₁ u η ∧
    volume (Rejected fam C₁ Q) < ENNReal.ofReal η

theorem free_budget (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi)
    (est : PressureFive S l K C₁)
    (cond : ∀ n, ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ) :
    Budget S l K C₁ Q := by
  obtain ⟨u,v⟩ := est
  obtain ⟨η,p,w⟩ := v.comparison.2
  have sub : window fam C₁ ⊆ (Energy.cut fam h0 (Recon.room h0 hI)).I :=
    Icc_subset_Icc le_rfl ((sub_le_self _ h0.le).trans hI)
  have a : ∀ᵐ x ∂volume.restrict (window fam C₁), ∀ n, Q n x :=
    ae_restrict_of_ae_restrict_of_subset sub (ae_all_iff.mpr cond)
  have b := ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp a)
  refine ⟨u,v,η,w,?_⟩
  have z : volume (Rejected fam C₁ Q) = 0 := by
    refine measure_mono_null ?_ b
    exact fun _ t g => t.2 (g t.1)
  rw [z]
  exact ENNReal.ofReal_pos.mpr p

theorem within_budget (lat : Lattices fam j l) (hK : 0 < K) (S : Disk fam) (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (budget : Budget S l K C₁ Q) :
    ∃ x ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n x) ∧
      ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
        Energy.Choice ((fam.tr x).sub p c hp hc) ∧
        VacuumLower (tr := (fam.tr x).sub p c hp hc) (fun i N => S.w x (p i) (c N)) := by
  obtain ⟨u,a,η,b,w⟩ := budget
  obtain ⟨E,_,r,s,t⟩ :=
    pressure_set lat hK S h0 hI a.size a.comparison b a.floor a.shift a.sign
      (Q := fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  have lt : volume (Rejected fam C₁ Q) < volume E :=
    w.trans_le ((ENNReal.ofReal_le_of_le_toReal) r)
  have no : ¬ E ⊆ Rejected fam C₁ Q := fun g => not_lt_of_ge (measure_mono g) lt
  obtain ⟨x,hx,ok⟩ := Set.not_subset.mp no
  exact ⟨x,(t x hx).1,Classical.byContradiction fun d => ok ⟨s hx,d⟩,(t x hx).2.2⟩

end SelectedVacua

#print axioms SelectedVacua.free_budget
#print axioms SelectedVacua.within_budget
