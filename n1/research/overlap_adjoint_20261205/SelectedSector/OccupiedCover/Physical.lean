import OccupiedCover.Measure
import OccupiedCover.ComponentBound
import OccupiedCover.Budget
import RetainedPaths.BothRows

/-! Join the two original occurrence budgets at one inverse. The same recorded cover works for every prescribed site and every fixed moment. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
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
local instance physicalCoverSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
variable {m l : ℕ} [NeZero m] [NeZero l] {U : chart → Config (l*m)} {xf : f → ActualFiniteSU2OverlapU01.Site (l*m)}
    {yg : g → ActualFiniteSU2OverlapU01.Site (l*m)} {zj : J → ActualFiniteSU2OverlapU01.Site (l*m)} {r b rp rm sj p : ℝ} {w : J → ℝ}
    {A₀ : chart → Matrix J (f ⊕ g) ℂ} {Q₀ : chart → Matrix (f ⊕ g) J ℂ}
    {T : chart → Matrix J J ℂ}
    {W : Paths chart α (f ⊕ g) J} {E : Paths chart α J J}
    {B' Pplus J₀ Pc Pminus P : Paths chart α f f}
    {AF : Paths chart α J f} {AG : Paths chart α J g}

open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851
variable {b₀ M r₀ : ℕ} (origin : Index)
    (root : I → ActualNativeFaceSelectorBall851.Site (l*m))
    (old : I → Finset (ActualNativeFaceSelectorBall851.Site (l*m)))
    (forced : I → Prop) {δ ηr ηf : ℝ}

include o data in
theorem physical
    (pp : 0 ≤ δ) (large : 2*δ*(tileCount M:ℝ) ≤ l)
    (radius : 0 < r₀) (reserve : 8*1 ≤ α*r₀)
    (fit : (⌈2*Real.log (r^2)⌉₊ : ℝ)+1 ≤ α*r₀)
    (pos : 0 < b₀) (fineRange : r₀ ≤ 2*b₀)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (slotSite xf (key i j)) ∈ old i)
    (regular : ∀ u y (v : Finset I), (∀ i ∈ v, ¬ forced i ∧ root i = y) →
      ∑ i ∈ v, oldPrice old a r₀ u i ≤ ηr)
    (flagged : ∀ u y (v : Finset I), (∀ i ∈ v, forced i ∧ y ∈ old i) →
      ∑ i ∈ v, oldPrice old a r₀ u i ≤ ηf)
    (ha : 0 ≤ α) (hr : 1 ≤ r) (dc : 1 ≤ b) (cmp : Resolves V.projection A₀ Q₀)
    (inputs : scaledInputs V T w r b B' AF AG) (defect : weightedDefect V T w r b q D W E)
    (graph : localData U xf xf B') (fine : localData U zj xf AF) (coarse : localData U zj yg AG)
    (seed : localData U (Sum.elim xf yg) zj W) (err : localData U zj zj E)
    (args : localArguments U xf Pplus J₀ Pc Pminus P)
    (arg : ArgumentBounds Pplus J₀ Pc Pminus P rp rm sj p)
    (pc : ∀ u, Pc.read u = 1 - P.read u)
    (cap : r^3 ≤ h) (hη : 0 ≤ ηr+ηf) [Countable I]
    (mo : MeasuredOwners V1 chart ratio score) (ma : ∀ i, Measurable (fun u => a u i)) :
    let s := openFactor rp rm sj p b
    let z := squareFactor rp rm sj p b
    let cost := pairFactor rp rm sj p b
    let cut := ⌈2*Real.log (r^2)⌉₊
    widthCost s z 1 cost ≤ r^3 →
    ∃ N, Resolves V.projection V.compressed N ∧
      ∃ L : physicalLayers α (s/r^3) z V N Pplus.read J₀.read Pminus.read P.read,
      ∃ Jp : ∀ v : labels L.opened L.paired key cut h, Fin (n v.1) → chains (l*m),
        shortEnough L.opened L.paired key cut r₀ Jp ∧
        realized (β := β) (Q := Q) (ratio := ratio) (score := score)
          (Kc := Kc) (Dc := Dc) (ac := ac) (R := R) (S := S) (k := k)
          (e := e) (x := x) (c := c) (t := t)
          G1 V1 key a origin old b₀ r₀ M δ (ηr+ηf) cut U (slotSite xf) (Sum.elim yg yg) L Jp := by
  intro s z cost cut small
  have pr := zero_lt_one.trans_le hr
  have nb := zero_le_one.trans dc
  have prp := arg.pos
  have prm := arg.neg
  have jp := arg.spin
  have ppj := arg.proj
  have hs : 0 ≤ s := by unfold s openFactor; positivity
  have hd : 0 ≤ cost := by unfold cost pairFactor; positivity
  have pay := incoming (d := n) root old a forced base regular flagged (width_nn pr hs hd z)
    (width_small pr _ _ _ small)
  obtain ⟨N,inv,L,op,paired,bd⟩ :=
    both_rows ha hr dc cmp inputs defect graph fine coarse seed err args arg pc
  obtain ⟨Jp,hrec,len⟩ := roster (h := h) L.opened L.paired key cut ha radius reserve fit
    op.walks paired.walks
  exact ⟨N,inv,L,Jp,len,realize_integral G1 V1 o data key a origin root old cut L ha pp pr cap hs hd
    (choose_cut pr) bd.1 hη mo op.meas paired.meas ma large pos fineRange base occ pay Jp hrec⟩

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.physical
