import GeneratedRatios.Law

/-! Remaining primitive hypotheses for a generated component. Only absolute path rows, the physical owner data and score growth remain as numerical inputs here. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
open ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851 ActualWickGeneratedBase851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
open ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open ActualPrincipalGramSpectral851 (actualWindow)
variable {Y Seed F B C K A H Fr De Tag Pr Out SK : Type}
  [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
  [LinearOrder Out] [Fintype SK]
variable {n : ℕ} {O : Fin n → Type} [∀ i, Fintype (O i)]
  {PT : (i : Fin n) → SK → Type} [∀ i j, Fintype (PT i j)]
variable {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
  (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
  (V : ActualOwnerValues (Z:=ι → ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
  (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
  (e : κ × χ ↪ ι) (R : ℝ)
variable {X : Type} [Fintype X] [DecidableEq X] (U : Matrix X X ℝ)
  (P : NativeWindowRoster X) (j : X → ℝ) (β : ℂ) (g : ℝ) (loc : ι ↪ X)
  (lab : γ ↪ RatioLabel X ι) (score : (ι → ℝ) → ℂ)
variable {c t s b scalarCap S : ℝ} {k : ℕ}

structure Primitives (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (V : ActualOwnerValues (Z:=ι → ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
      (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
    (β : ℂ) (score : (ι → ℝ) → ℂ) (c t s b scalarCap S : ℝ) (k : ℕ) where
  obs : Observations V
  paths : Paths W
  measurable : Measurable score
  radius : 0 ≤ G.r
  diam : ∀ l x, x ∈ G.anchors l → ∀ y, y ∈ G.anchors l → dist x y ≤ 8*G.r
  frozen : ∀ l ∈ G.frozen, ∃ i, G.fsite l ∈ originalFullSeedHalo851 G.sites G.r i
  positive : ∀ h, 0 ≤ G.w h
  normalized : ∑ h, G.w h = 1
  excluded : ∀ owner h p, actualInnerUnionMask G.sites G.r owner (G.affine h p) = true →
    G.selected h p = false
  owner : ∀ (owner : originalFullSeedComponent851 G.sites G.r) z,
    GeneratedOwnerNumerics G.sites G.r owner G.fine G.noise G.coarse G.compl G.affine
      (V.rows z) G.w G.selected (V.cur z) (V.mean z) β G.frozen G.fsite (V.sg z)
      G.anchorsDe G.anchorsTag G.anchorsPr G.kindPr (V.detLog z) (V.likelihood z) (V.profile z) c t
  height : 0 < W.h
  pair_pos : 0 < b
  scalar_nn : 0 ≤ scalarCap
  open_nn : 0 ≤ s
  open_row : ∀ z i, ∑ p, ‖W.openCoeff z i p‖ ≤ s
  pair_row : ∀ z i, ∑ j, ∑ p, ‖W.pairCoeff z i j p‖ ≤ b
  scalar : ∀ z, ‖W.scalar z‖ ≤ scalarCap
  price : 0 ≤ S
  growth : ∀ z, ‖score z‖ ≤ S*(1+∑ i, (z i)^2)^k

theorem tilt {Kc : ℝ} (h : 0 < Kc) :
    0 ≤ 1/(4*Kc) ∧ 2*(1/(4*Kc)) ≤ 1/(2*Kc) := by
  exact ⟨by positivity,by apply le_of_eq; field_simp; norm_num⟩

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.Primitives
#print axioms XuGap.GeneratedRatios.tilt
