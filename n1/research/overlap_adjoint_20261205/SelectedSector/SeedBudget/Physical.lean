import SeedBudget.Placed

/-! Register the frozen normalization, current and flat principal windows and conditional frame and bond laws at the specified sample. Only the physical matrices and laws are required. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
open ActualGeneratedComponentIntegrated851 ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedMandatorySplit851
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
variable {F B C K A H : Type} [Fintype H]
variable (d : Anchors m F B C K A H) (s : Choices) {J T : Type} [Fintype J] [Fintype T]
variable {Z : Type} (V1 : ActualOwnerValues (Z := Z) (F := F) (B := B) (C := C) (K := K)
    (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
    (Pr := Profiles l m (regular l V δ fine block tree r)))
    {g₀ g : ℝ} {β : ℂ}
open PhysicalWindows (Coordinate)

structure ReadAt (V1 : ActualOwnerValues (Z := Z) (F := F) (B := B) (C := C) (K := K)
    (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
    (Pr := Profiles l m (regular l V δ fine block tree r)))
    (s : Choices) (J T : Type) [Fintype J] [Fintype T] (β : ℂ) (z : Z) where
  scale : V1.sg z = chart s.j β
  current : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ
  flat : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ
  pos : current.PosDef
  flatPos : flat.PosDef
  lo : (current - s.lower • (1 : Matrix _ _ ℝ)).PosSemidef
  hi : (s.upper • (1 : Matrix _ _ ℝ) - current).PosSemidef
  flatLo : (flat - s.lower • (1 : Matrix _ _ ℝ)).PosSemidef
  flatHi : (s.upper • (1 : Matrix _ _ ℝ) - flat).PosSemidef
  det : ∀ hr : 0 ≤ r, V1.detLog z = paired pos flatPos hr
  frame : Site m → Density J
  bond : (Site m → J) → Link m → Density T
  frames : Site m → J
  bonds : Link m → T
  tags : V1.likelihood z = likelihood frame bond frames bonds

theorem exp_cap {x y : ℝ} (h : Real.log (max 1 x) ≤ y) : x ≤ Real.exp y :=
  (le_max_right _ _).trans ((Real.log_le_iff_le_exp
    (zero_lt_one.trans_le (le_max_left _ _))).mp h)

omit [Fintype H] in
theorem receipts (pay : Paid (rates l s J T) g₀ g r t β) (hβ : ‖β*(g:ℂ)^2‖ ≤ s.D)
    (z : Z) (a : ReadAt V1 s J T β z) (o : originalFullSeedComponent851 (sites l V δ fine block) r) :
    Ancillary (geometry l V δ fine block tree r d) V1 (rates l s J T) g₀ z o := by
  constructor
  · rw [a.scale]
    exact frozen_charge s.haar pay.coupling hβ (exp_cap (le_max_left _ _)) pay.logs
  · intro i _
    rw [a.det (zero_le_one.trans pay.radius)]
    exact (paired_charge a.pos a.flatPos a.lo a.hi a.flatLo a.flatHi s.spectral _ i).trans
      (le_max_of_le_right (le_max_left _ _))
  intro i _
  rw [a.tags]
  have h := likelihood_charge a.frame a.bond a.frames a.bonds i
  exact ⟨h.1,h.2.trans (exp_cap (le_max_of_le_right (le_max_right _ _)))⟩

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.ReadAt
#print axioms XuGap.SeedBudget.exp_cap
#print axioms XuGap.SeedBudget.receipts
