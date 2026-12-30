import SignedRows.LocalSolution
import SignedRows.IntegratedClasses
import SignedRows.InputScale

/-! The same measured occupied rows realize the common inverse, retain the actual support of each word, and recover the full selected signed integral with the original density. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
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
local instance (sites : Seed → Finset Y) (r : ℝ) :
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
theorem physical_integral
    (ha : 0 ≤ α) (hr : 0 < r) (dc : 1 ≤ b) (cmp : Resolves V.projection A₀ Q₀)
    (inputs : scaledInputs V T w r b B' AF AG) (defect : weightedDefect V T w r b q D W E)
    (graph : localData U xf xf B') (fine : localData U zj xf AF) (coarse : localData U zj yg AG)
    (seed : localData U (Sum.elim xf yg) zj W) (err : localData U zj zj E)
    (labels : localArguments U xf Pplus J₀ Pc Pminus P)
    (arg : ArgumentBounds Pplus J₀ Pc Pminus P rp rm sj p)
    (pc : ∀ u, Pc.read u = 1 - P.read u)
    (cap : r^3 ≤ h) (hB : 0 ≤ B₀) [Countable I]
    (mo : MeasuredOwners V1 chart ratio score) (ma : ∀ i, Measurable (fun u => a u i)) :
    let s := max (rp*sj+rm) (max p 1)*(2*b^3)
    let z := 2*(2*((rm+(p+1))*(2*(4*b^4))*(rp*sj+(p+1))))
    (∀ u (v : Finset I), ∑ i ∈ v, ‖a u i‖ *
      ((1-Real.exp (-(1:ℝ)/4))⁻¹ * Real.sqrt (1+z^2)*(1+s) / r^3)^(n i) ≤ B₀) →
    ∃ N, Resolves V.projection V.compressed N ∧
      ∃ L : physicalLayers α (s/r^3) z V N Pplus.read J₀.read Pminus.read P.read,
        (∀ i (τ : Fin (n i) → ℕ) (y : Finset (SignedSlot g)) u v, a u i = a v i →
          (∀ j (l : Link m), inLayer α (slotSite xf (key i j)) (τ j) l.1 → U u l = U v l) →
          classTerm L.opened L.paired key h a ⟨i,τ⟩ y u =
            classTerm L.opened L.paired key h a ⟨i,τ⟩ y v) ∧
        let F := fun v => selectedPayload G1 V1 β ratio score chart
          (classTerm L.opened L.paired key h a v)
        let G := selectedPayload G1 V1 β ratio score chart
          (fun y u => V.family N Pplus.read J₀.read Pminus.read P.read key h a u y)
        let ρ := MagneticGrid.originalJoinedDensity944 Q β
        (∑' v, ∑ y, ∫⁻ z, ENNReal.ofReal (reserve v.2 * ‖ρ z * F v y z‖)) ≤
          integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀) ∧
        (∀ v y, Integrable (fun z => ρ z * F v y z)) ∧
        (∀ y, HasSum (fun v => ∫ z, ρ z * F v y z) (∫ z, ρ z * G y z)) := by
  intro s z price
  have r0 := lt_of_lt_of_le (pow_pos hr 3) cap
  have d0 := zero_le_one.trans dc
  have s0 : 0 ≤ s := mul_nonneg
    ((show (0:ℝ) ≤ 1 from zero_le_one).trans ((le_max_right p 1).trans (le_max_right _ _)))
    (by positivity)
  have bnd := input_scale (n := n) a hr cap s0 price
  have sol := weighted_layers ha hr dc cmp inputs defect graph fine coarse seed err labels arg pc
  rw [← mul_div_assoc] at sol
  obtain ⟨N,hN,L,op,pr⟩ := sol
  refine ⟨N,hN,L,?_,integrated_classes G1 V1 o data key a L ha r0 hB bnd mo op.meas pr.meas ma⟩
  intro i τ y u v ea el
  simp only [classTerm,ea,word_local (h := h) (key i) τ op.walks pr.walks ha u v el y]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.physical_integral
