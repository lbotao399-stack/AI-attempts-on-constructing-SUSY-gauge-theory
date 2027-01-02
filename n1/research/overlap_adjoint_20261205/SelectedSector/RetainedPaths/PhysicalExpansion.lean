import RetainedPaths.ReadCosts
import RetainedPaths.BothRows
import RetainedPaths.IntegratedItems

/-! One projected inverse on the selected chart, one explicit length cut and one paid read cover for every retained label. Absolute convergence and signed integral recovery use the unmodified density. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance recordedSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k e d x ratio score chart)

open OriginalActualThreeListArgumentMatrices948
variable {f g J I : Type} [Fintype f] [Fintype g] [Fintype J] [DecidableEq f] [DecidableEq g]
    [DecidableEq J] [LinearOrder (SignedSlot g)] {α q h : ℝ}
    {V : Transfer chart f g J} {D : chart → Matrix (f ⊕ g) J ℂ}
    {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots f) (a : chart → I → ℂ)

open ActualFiniteSU2OverlapU01
variable {m : ℕ} [NeZero m] {U : chart → Config m} {xf : f → Site m}
    {yg : g → Site m} {zj : J → Site m} {r b rp rm sj p : ℝ} {w : J → ℝ}
    {A₀ : chart → Matrix J (f ⊕ g) ℂ} {Q₀ : chart → Matrix (f ⊕ g) J ℂ}
    {T : chart → Matrix J J ℂ}
    {W : Paths chart α (f ⊕ g) J} {E : Paths chart α J J}
    {B' Pplus J₀ Pc Pminus P : Paths chart α f f}
    {AF : Paths chart α J f} {AG : Paths chart α J g}

include o data in
theorem physical_expansion {δ : ℝ} {radius : ℕ}
    (hc : 0 ≤ δ) (positive : 0 < radius) (budget : 8*δ ≤ α*radius)
    (fit : (⌈2*Real.log (r^2)⌉₊ : ℝ)+1 ≤ α*radius)
    (ha : 0 ≤ α) (hr : 1 ≤ r) (dc : 1 ≤ b) (cmp : Resolves V.projection A₀ Q₀)
    (inputs : scaledInputs V T w r b B' AF AG) (defect : weightedDefect V T w r b q D W E)
    (graph : localData U xf xf B') (fine : localData U zj xf AF) (coarse : localData U zj yg AG)
    (seed : localData U (Sum.elim xf yg) zj W) (err : localData U zj zj E)
    (labels : localArguments U xf Pplus J₀ Pc Pminus P)
    (arg : ArgumentBounds Pplus J₀ Pc Pminus P rp rm sj p)
    (pc : ∀ u, Pc.read u = 1 - P.read u)
    (cap : r^3 ≤ h) (hB : 0 ≤ B₀) [Countable I]
    (mo : MeasuredOwners V1 chart ratio score) (ma : ∀ i, Measurable (fun u => a u i)) :
    let s := openFactor rp rm sj p b
    let z := squareFactor rp rm sj p b
    let d := pairFactor rp rm sj p b
    let cut := ⌈2*Real.log (r^2)⌉₊
    (∀ u (v : Finset I), ∑ i ∈ v, ‖a u i‖ * (widthCost s z δ d / r^3)^(n i) ≤ B₀) →
    ∃ N, Resolves V.projection V.compressed N ∧
      ∃ L : physicalLayers α (s/r^3) z V N Pplus.read J₀.read Pminus.read P.read,
      ∃ H, recorded L.opened L.paired key cut U (slotSite xf) (Sum.elim yg yg) radius h δ H ∧
        Countable (indices L.opened L.paired key cut h δ) ∧
        let F := fun v : indices L.opened L.paired key cut h δ => selectedPayload G1 V1 β ratio score chart
          (item L.opened L.paired key cut a v)
        let G := selectedPayload G1 V1 β ratio score chart
          (fun y u => V.family N Pplus.read J₀.read Pminus.read P.read key h a u y)
        let ρ := MagneticGrid.originalJoinedDensity944 Q β
        (∑' v, ∑ y, ∫⁻ z, ENNReal.ofReal (expense δ (H v) v.2.val * ‖ρ z * F v y z‖)) ≤
          integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀) ∧
        (∀ v y, Integrable (fun z => ρ z * F v y z)) ∧
        (∀ y, HasSum (fun v => ∫ z, ρ z * F v y z) (∫ z, ρ z * G y z)) := by
  intro s z d cut pay
  have pr := zero_lt_one.trans_le hr
  have nb := zero_le_one.trans dc
  have prp := arg.pos
  have prm := arg.neg
  have jp := arg.spin
  have pp := arg.proj
  have hs : 0 ≤ s := by unfold s openFactor; positivity
  have hd : 0 ≤ d := by unfold d pairFactor; positivity
  obtain ⟨N,inv,L,op,paired,bd⟩ :=
    both_rows ha hr dc cmp inputs defect graph fine coarse seed err labels arg pc
  obtain ⟨H,cover⟩ := records (h := h) L.opened L.paired key cut ha positive hc budget fit
    op.walks paired.walks
  have ct : Countable (indices L.opened L.paired key cut h δ) :=
    indices_countable _ _ _ _ ha ((pow_pos pr 3).trans_le cap) hc
      (div_nonneg hs (pow_nonneg pr.le _)) L.op bd.1 L.sq
  obtain ⟨money,hi,eq⟩ := integrated_items G1 V1 o data key a cut L ha hc pr cap hs hd
    (choose_cut pr) bd.1 hB pay mo op.meas paired.meas ma
  refine ⟨N,inv,L,H,cover,ct,?_,hi,eq⟩
  refine le_trans (ENNReal.tsum_le_tsum fun v => Finset.sum_le_sum fun y _ =>
    lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_) money
  exact mul_le_mul_of_nonneg_right (recorded.cost _ _ _ _ cover v) (norm_nonneg _)

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.physical_expansion
