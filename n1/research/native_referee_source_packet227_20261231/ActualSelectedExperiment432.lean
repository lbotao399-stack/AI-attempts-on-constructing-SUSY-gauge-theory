import ActualSelectedColumns432
import ActualAvailable432
import ActualUniformPanelCosts432

/-! Assemble the literal experiment after the ONE counted selection.
The remaining hypotheses are actual original local Ward/contact and
quantitative per-word bounds, not arbitrary selected experiment data. -/
namespace ChargeCalibration
open Filter Topology LatticeGap
open scoped BigOperators
noncomputable section

def massKey {m : ℕ} (k : Fin m) : SelectedCoordinate m :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))

/-- The selected fixed mass word limits are part of the very same
coordinate product as the current and the seven calibration rows. -/
def selectedMassRead {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L : ℝ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (A : ActualSelectionInput tr i c L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t)))
    (z : ℂ) (W m : ℝ) (u : Direction)
    (contact : Tendsto (fun n => readSum (mass.coeff u) (fun k =>
      qRefWordRead tr i (c (j n)) 0 (A.columns (c (j n))) (A.t (c (j n))) (A.h (c (j n)))
        mass.profiles (mass.word k))) atTop (𝓝 ((m:ℂ)*z)))
    (cost : ∀ k, ‖b (massKey k)‖ ≤ mass.price k * W) :
    ActualMassRead tr i (c ∘ j) A.columns A.t A.h z C W m mass u where
  observed := fun k => b (massKey k)
  limits := by
    intro k
    simpa [ActualSelectionInput.coordinate,massKey,Function.comp_apply] using B (massKey k)
  contact := contact
  cost := cost

/-- Exact fixed-cell quantitative costs; the three mixed Wick
readings are already the actual fixed Gaussian integrals. -/
structure ActualUniformCellCost (d : Cell) where
  C P H : ℝ
  e : ℕ → ℝ
  C_nonneg : 0 ≤ C
  P_nonneg : 0 ≤ P
  H_one : 1 ≤ H
  e_nonneg : ∀ q, 0 ≤ e q
  C₀_eq : d.C₀ = 32*(C*(H+1)+H)*P
  ε_eq : ∀ q, d.ε q = 32*e q

/-- All physical residuals and estimates after the selected
refinement. In particular the Ward terms use the actual cutoff
current coefficients, not the selected direction at finite cutoff.
No field or scalar estimate is asserted by the compactness lemma. -/
structure SelectedExperimentOperands {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {d : Cell} (F : ActualFixedCell d) (cost : ActualUniformCellCost d)
    (A : ActualSelectionInput tr i c d.k.L d.s F.free d.C F.mass)
    (b : SelectedCoordinate F.mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t)))
    (K : SelectedCurrentCosts d.k A)
    (W a m : ℝ) where
  ward : ∀ q > d.s, ActualColumnWardResiduals (tr.a q) a
    (fun n => A.physical.coeff (j n) q)
    (finiteReadings tr i q (c ∘ j) A.columns A.t A.h (A.profiles q))
  mass_contact : Tendsto (fun n =>
      readSum (F.mass.coeff ((selectedActualChain K (selectedCurrentConvergence A b j B)).dir 0))
        (fun k => qRefWordRead tr i (c (j n)) 0 (A.columns (c (j n)))
          (A.t (c (j n))) (A.h (c (j n))) F.mass.profiles (F.mass.word k)))
    atTop (𝓝 ((m:ℂ)*d.z))
  mass_cost : ∀ k, ‖b (massKey k)‖ ≤ F.mass.price k * W
  spin_bound : ∀ q > d.s,
    (selectedCurv b q)^2*(selectedSpin b q)^2 ≤ cost.C*(d.k.L^(2/5:ℝ))^q
  h_bound : ∀ q > d.s, (selectedSpin b q)^4 ≤ cost.H
  cell_word : ∀ q (hq : d.s<q) r (k : Fin (readTemplate r).n),
    ‖(selectedQRead A b j B q hq).observed ((readTemplate r).word k) -
      actualPartitionWord (selectedScalarRead A b j B q hq).scalar ((readTemplate r).word k)‖ ≤
      (cost.P*(d.k.L^(2/5:ℝ))^q)*W/decay d.k.L q
  free_word : ∀ q (hq : d.s<q) r (k : Fin (readTemplate r).n),
    ‖(rowScale r ((selectedActualChain K (selectedCurrentConvergence A b j B)).frame q):ℂ) *
      actualPartitionWord (selectedScalarRead A b j B q hq).scalar ((readTemplate r).word k) -
      freeWordRead (F.free.base.read 1) ((readTemplate r).word k)‖ ≤ cost.e q

/-- Literal seven-row typed panel from the original scalar table
and fixed Gaussian reference, using the exact 32-term bound. -/
def selectedRawPanel {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {d : Cell} {F : ActualFixedCell d} {cost : ActualUniformCellCost d}
    {A : ActualSelectionInput tr i c d.k.L d.s F.free d.C F.mass}
    {b : SelectedCoordinate F.mass.n → ℂ} {j : ℕ → ℕ}
    {B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t))}
    {K : SelectedCurrentCosts d.k A} {W a m : ℝ}
    (E : SelectedExperimentOperands F cost A b j B K W a m)
    (q : ℕ) (hq : d.s < q) :
    ActualRawPanel ((selectedActualChain K (selectedCurrentConvergence A b j B)).frame q)
      d.b d.k.L q W d.C₀ (d.ε q) where
  observed := (selectedQRead A b j B q hq).observed
  partition := actualPartitionWord (selectedScalarRead A b j B q hq).scalar
  wick := freeWordRead (F.free.base.read 1)
  price := fun _ _ => cost.P*(d.k.L^(2/5:ℝ))^q
  remainder := fun _ _ => cost.e q
  free := by
    rw [F.reference_eq]
    exact freeValues_of_literal_rows F.free F.freeIdentities
  bounds := by
    intro r
    rw [cost.C₀_eq,cost.ε_eq]
    exact estimates_of_uniform_word_bounds r _ _ q W cost.C cost.P (cost.e q) cost.H
      d.k.hL cost.C_nonneg cost.P_nonneg (cost.e_nonneg q) cost.H_one
      (E.spin_bound q hq) (E.h_bound q hq) _ _ _ (E.cell_word q hq r) (E.free_word q hq r)

/-- The actual physical experiment, with every observed row,
current direction, mass projection and scalar sum bound to the one
selected physical history. -/
def selectedExperiment {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {d : Cell} {F : ActualFixedCell d} {cost : ActualUniformCellCost d}
    {A : ActualSelectionInput tr i c d.k.L d.s F.free d.C F.mass}
    {b : SelectedCoordinate F.mass.n → ℂ} {j : ℕ → ℕ}
    {B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t))}
    {K : SelectedCurrentCosts d.k A} {W a m : ℝ}
    (E : SelectedExperimentOperands F cost A b j B K W a m) :
    ActualExperiment d W a m tr i (c ∘ j) A.columns A.t A.h F.free.base F.mass where
  chain := selectedActualChain K (selectedCurrentConvergence A b j B)
  profiles := A.profiles
  qread := selectedQRead A b j B
  physical := selectedCurrentBinding K (selectedCurrentConvergence A b j B)
  panel := selectedRawPanel E
  same_panel := fun _ _ => rfl
  ward := by
    intro q hq
    simpa only [selectedCurrentBinding,reindexRestricted_coeff] using E.ward q hq
  mass := selectedMassRead A b j B d.z W m _ E.mass_contact E.mass_cost

end
end ChargeCalibration

#print axioms ChargeCalibration.selectedMassRead
#print axioms ChargeCalibration.selectedExperiment

namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy
noncomputable section

/-- Local actual fixed-period packets on the given eligible history.
After the common counted selection one may refine once more for
local contact algebra and trace scalar arrays; all selected columns,
word and scalar limits survive this further refinement. -/
structure OriginalCellAt {fam : CouplingFamily} (S : Disk fam) (δ : ℝ) (i : ℕ)
    (c : ℕ → ℕ) (d : Cell) (F : ActualFixedCell d) (cost : ActualUniformCellCost d)
    (W r : ℝ) where
  data : ActualSelectionInput (fam.tr δ) i c d.k.L d.s F.free d.C F.mass
  costs : SelectedCurrentCosts d.k data
  bound : SelectedCoordinate F.mass.n → ℝ
  bounded : ∀ t, ∀ᶠ n in atTop, ‖data.coordinate n t‖ ≤ bound t
  algebra : ∀ b (j : ℕ → ℕ), StrictMono j →
    (B : ∀ t, Tendsto (fun n => data.coordinate (j n) t) atTop (𝓝 (b t))) →
      ∃ (a m : ℝ) (l : ℕ → ℕ) (Θ : Stress) (hl : StrictMono l), 0 < a ∧
        let B' : ∀ t, Tendsto (fun n => data.coordinate ((j ∘ l) n) t) atTop (𝓝 (b t)) :=
          fun t => (B t).comp hl.tendsto_atTop
        Nonempty (SelectedExperimentOperands F cost data b (j ∘ l) B' costs W a m) ∧
          ContactLimit a m r (S.L i ^ 4) Θ ∧
          Nonempty (ScalarTraceContrast fam δ i (c ∘ (j ∘ l)) Θ)

def OriginalCellSourceOn {fam : CouplingFamily} (S : Disk fam) (E : Set ℝ)
    (n₀ M : ℝ) (k : ℕ) (d : Cell) (F : ActualFixedCell d) (cost : ActualUniformCellCost d) : Prop :=
  ∀ i, ∀ δ ∈ Ioo fam.lo fam.hi, δ ∈ E → ∀ c : ℕ → ℕ, StrictMono c →
  ∀ D r : ℝ, 0 < D → 0 < r →
    Tendsto (fun j => Real.exp (-S.w δ i (c j)) * ZA fam δ i (c j)) atTop (𝓝 D) →
    Tendsto (fun j => rat (fam.tr δ) i (c j)) atTop (𝓝 r) →
      Nonempty (OriginalCellAt S δ i c d F cost
        (weight (deficit n₀ (S.L i) M D) M (volume n₀ k)) r)

/-- Exact typed AvailableOn obtained from the actual counted
selection and original fixed-period source, including one shared
further refinement. This is not an assertion of the RG estimates. -/
theorem availableOn_of_original_cell {fam : CouplingFamily} {S : Disk fam}
    {E : Set ℝ} {n₀ M : ℝ} {k : ℕ} {d : Cell}
    {F : ActualFixedCell d} {cost : ActualUniformCellCost d}
    (H : OriginalCellSourceOn S E n₀ M k d F cost) :
    ActualAvailableOn S E n₀ M k d F := by
  intro i δ hδ hE c hc D r hD hr hDlim hrlim
  obtain ⟨A⟩ := H i δ hδ hE c hc D r hD hr hDlim hrlim
  obtain ⟨b,j,hj,B⟩ := select_calibration_coordinates A.data A.bound A.bounded
  obtain ⟨a,m,l,Θ,hl,ha,hrest⟩ := A.algebra b j hj B
  dsimp only at hrest
  obtain ⟨⟨O⟩,Hcontact,⟨T⟩⟩ := hrest
  let B' : ∀ t, Tendsto (fun n => A.data.coordinate ((j ∘ l) n) t) atTop (𝓝 (b t)) :=
    fun t => (B t).comp hl.tendsto_atTop
  refine ⟨a,m,j ∘ l,A.data.columns,A.data.t,A.data.h,Θ,hj.comp hl,ha,?_,Hcontact,⟨T⟩⟩
  refine ⟨selectedExperiment O,
    (fun q hq => reindexScalar (A.data.ledger q hq) (j ∘ l)),
    (fun q hq => selectedScalarRead A.data b (j ∘ l) B' q hq),?_⟩
  intro q hq
  exact ⟨rfl,rfl⟩

/-- Final original DAG EnergyGrowth receiver with the actual sources:
the original source supplies only microscopic bounded data, local
physical residuals and trace arrays; selection and calibration are
performed by the explicit constructions above. -/
theorem actual_energyGrowth_from_original {fam : CouplingFamily} {S : Disk fam}
    {E : Set ℝ} {n₀ M ν : ℝ}
    (hn : 0 < n₀) (hb : PartitionBound S) (hv : CouplingRate S)
    (src : ∀ k : ℕ, ∃ (d : Cell) (F : ActualFixedCell d) (cost : ActualUniformCellCost d),
      d.k.ν ≤ ν ∧ OriginalCellSourceOn S E n₀ M k d F cost)
    (dense : GoodApproaches (fam := fam) E) (cont : LocalLimitContinuation S) :
    EnergyGrowth S := by
  apply actual_energyGrowth hn hb hv _ dense cont
  intro k
  obtain ⟨d,F,cost,hν,H⟩ := src k
  exact ⟨d,F,hν,availableOn_of_original_cell H⟩

end
end ChargeCalibration

#print axioms ChargeCalibration.availableOn_of_original_cell
#print axioms ChargeCalibration.actual_energyGrowth_from_original
