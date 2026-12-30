import SignedRows.LocalArguments
import SignedRows.PhysicalLayers

/-! A resolved transfer with local data is an input to the support-sensitive coefficient theorem. The complement uses the identical internal paths with the opposite sign. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]

open OriginalActualThreeListArgumentMatrices948 OriginalOffcapInheritedThreeListPair948
variable {Ω F G J : Type} [MeasurableSpace Ω] {U : Ω → Config m} {α : ℝ}
    {X : F → Site m} {Y : G → Site m} {Z : J → Site m}
    {Pplus J₀ Pc Pminus P M Mc : Paths Ω α F F} {Ep : Paths Ω α G F} {Eh : Paths Ω α F G}

variable [Fintype F] [DecidableEq F] [Fintype G] [Fintype J]
    {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}
    {e b rp rm sj p s q : ℝ}

structure localEnds (U : Ω → Config m) (X : F → Site m) (Y : G → Site m) (α e b : ℝ)
    (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ) where
  internal : Paths Ω α F F
  particle : Paths Ω α G F
  hole : Paths Ω α F G
  internalCost : squareBoth internal.price b
  particleCost : particle.transpose.cap e
  holeCost : hole.cap e
  internalRead : ∀ x, internal.read x = V.internal C x
  particleRead : ∀ x, particle.read x = V.particleEnd C x
  holeRead : ∀ x, hole.read x = V.holeEnd C x
  internalLocal : localData U X X internal
  particleLocal : localData U Y X particle
  holeLocal : localData U X Y hole

omit [MeasurableSpace Ω] in
theorem other_price (ha : 0 ≤ α) (hb : 1 ≤ b) (h : squareBoth M.price b) :
    squareBoth M.price (2*b) ∧ squareBoth (Paths.unit.add (M.scale (-1))).price (2*b) ∧
    ∀ x, (Paths.unit.add (M.scale (-1))).read x = 1 - M.read x := by
  refine ⟨h.increase (zero_le_one.trans hb) (by linarith),?_,fun x => ?_⟩
  · rw [Paths.add_price,Paths.unit_price,Paths.scale_price,norm_neg,norm_one,one_smul]
    exact (unit_square.increase zero_le_one hb).add h
  · rw [Paths.add_read _ _ ha,Paths.unit_read,Paths.scale_read _ _ ha,neg_one_smul,sub_eq_add_neg]

theorem localEnds.layers (d : localEnds U X Y α e b V C)
    (ha : 0 ≤ α) (hb : 1 ≤ b) (he : 0 ≤ e)
    (a : localArguments U X Pplus J₀ Pc Pminus P) (g : ArgumentBounds Pplus J₀ Pc Pminus P rp rm sj p)
    (pc : ∀ x, Pc.read x = 1 - P.read x) :
    ∃ L : physicalLayers α (max (rp*sj+rm) (max p 1)*e)
        (2*(2*((rm+(p+1))*(2*b)*(rp*sj+(p+1))))) V C Pplus.read J₀.read Pminus.read P.read,
      localData U (slotSite X) (Sum.elim Y Y) L.opened ∧
      localData U (slotSite X) (slotSite X) L.paired := by
  obtain ⟨hm,hc,cm⟩ := other_price ha hb d.internalCost
  refine ⟨⟨_,_,g.open_cap he d.particleCost d.holeCost,pair_squares g hm hc,?_,?_⟩,
    a.opened d.particleLocal d.holeLocal,a.paired d.internalLocal d.internalLocal.complement⟩
  · intro x
    rw [open_read _ _ _ _ _ _ _ ha x (pc x),d.particleRead,d.holeRead]
    rfl
  · intro x
    rw [physical_pair_eq _ _ _ _ _ _ _ ha x (pc x) (cm x),d.internalRead]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.localEnds
#print axioms XuGap.SignedRows.other_price
#print axioms XuGap.SignedRows.localEnds.layers
