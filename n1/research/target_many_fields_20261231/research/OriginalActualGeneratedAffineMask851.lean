import OriginalActualGeneratedSeedGeometry851
import OriginalActualInnerUnionReserve851
import Mathlib.Tactic

/-! Actual §10.3 generated frozen/active link masks and selected affine
mask from the literal complete possible-link list. The row is selected
exactly when this list meets an active link, never on a nonzero numeric
coefficient test. The anchor H2 reserve cannot be touched by any such
subtraction. -/
namespace XuGap.ActualGeneratedAffineMask851
open ActualGeneratedSeedGeometry851 ActualInnerOwnerRefinement851
 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851 NativeSchwartz
 ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed Row:Type}

def actualFrozenLink (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)
    (tree:ActualFiniteSU2OverlapU01.Link n→Bool)(e:ActualFiniteSU2OverlapU01.Link n):Bool:=by
  classical exact decide (tree e=false ∧ ∃ s:Seed,∃ y∈sites s,
    dist (nativeCenteredParent (m:=m) L e.1) y≤10*r ∨
      dist (nativeCenteredParent (m:=m) L (advance e.1 e.2)) y≤10*r)

def actualActiveLink (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)
    (tree:ActualFiniteSU2OverlapU01.Link n→Bool)(e:ActualFiniteSU2OverlapU01.Link n):Bool:=
  !tree e && !actualFrozenLink sites L r tree e

theorem actualActiveEndpointsFar (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)
    (tree:ActualFiniteSU2OverlapU01.Link n→Bool)(e:ActualFiniteSU2OverlapU01.Link n)
    (h:actualActiveLink sites L r tree e=true)(s:Seed)(y:NativeSite m)(hy:y∈sites s):
    10*r<dist (nativeCenteredParent (m:=m) L e.1) y ∧
    10*r<dist (nativeCenteredParent (m:=m) L (advance e.1 e.2)) y:=by
  classical
  change (!tree e && !actualFrozenLink sites L r tree e)=true at h
  simp only [Bool.and_eq_true_iff,Bool.not_eq_true_eq_eq_false] at h
  obtain ⟨htree,hf⟩:=h
  constructor
  · by_contra! hh
    have hn:actualFrozenLink sites L r tree e=true:=by
      simp only [actualFrozenLink,decide_eq_true_eq]
      exact ⟨htree,s,y,hy,Or.inl hh⟩
    rw [hf] at hn
    contradiction
  · by_contra! hh
    have hn:actualFrozenLink sites L r tree e=true:=by
      simp only [actualFrozenLink,decide_eq_true_eq]
      exact ⟨htree,s,y,hy,Or.inr hh⟩
    rw [hf] at hn
    contradiction

def actualGeneratedSelectedRow (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)
    (tree:ActualFiniteSU2OverlapU01.Link n→Bool)(potential:Row→Finset (ActualFiniteSU2OverlapU01.Link n))
    (p:Row):Bool:=by
  classical exact decide (∃ e∈potential p,actualActiveLink sites L r tree e=true)

theorem actualSelectedAnchorFar (sites:Seed→Finset (NativeSite m))(L:ℕ)(r b:ℝ)
    (tree:ActualFiniteSU2OverlapU01.Link n→Bool)(potential:Row→Finset (ActualFiniteSU2OverlapU01.Link n))
    (anchor:Row→NativeSite m)(hPotential:∀ p:Row,∀ e∈potential p,
      dist (anchor p) (nativeCenteredParent (m:=m) L e.1)≤b)
    (p:Row)(hp:actualGeneratedSelectedRow sites L r tree potential p=true)(s:Seed)(y:NativeSite m)(hy:y∈sites s):
    10*r-b<dist (anchor p) y:=by
  classical
  have hp':∃ e∈potential p,actualActiveLink sites L r tree e=true:=by
    simpa only [actualGeneratedSelectedRow,decide_eq_true_eq] using hp
  obtain ⟨e,he,ha⟩:=hp'
  have hf:=(actualActiveEndpointsFar sites L r tree e ha s y hy).1
  linarith [hPotential p e he,dist_triangle (nativeCenteredParent (m:=m) L e.1) (anchor p) y,
    dist_comm (nativeCenteredParent (m:=m) L e.1) (anchor p)]

theorem actualSelectedNoInner [Fintype Seed] (sites:Seed→Finset (NativeSite m))(L:ℕ)(r b:ℝ)(hb:2*r≤10*r-b)
    (tree:ActualFiniteSU2OverlapU01.Link n→Bool)(potential:Row→Finset (ActualFiniteSU2OverlapU01.Link n))
    (anchor:Row→NativeSite m)(hPotential:∀ p:Row,∀ e∈potential p,dist (anchor p) (nativeCenteredParent (m:=m) L e.1)≤b)
    (C:originalFullSeedComponent851 sites r)(p:Row)
    (hI:actualInnerUnionMask sites r C (anchor p)=true):
    actualGeneratedSelectedRow sites L r tree potential p=false:=by
  classical
  by_contra h
  have hs:actualGeneratedSelectedRow sites L r tree potential p=true:=by simpa using h
  obtain ⟨A,_,hA⟩:=(actualInnerUnionMem sites r C _).mp hI
  obtain ⟨s,_,y,hy,hdy⟩:=(actualInnerMaskMem sites r A _).mp hA
  have hh:=actualSelectedAnchorFar sites L r b tree potential anchor hPotential p hs s y hy
  linarith

end
end XuGap.ActualGeneratedAffineMask851
#print axioms XuGap.ActualGeneratedAffineMask851.actualActiveEndpointsFar
#print axioms XuGap.ActualGeneratedAffineMask851.actualSelectedAnchorFar
#print axioms XuGap.ActualGeneratedAffineMask851.actualSelectedNoInner
