import OriginalShortFullIncidentMandatoryFrozenOwner851
import Mathlib.Tactic

/-! Direct actual full seed halo-to-anchor metric radius and
adjacency. Actual first typed seed anchors have d0=2 by the
true compound parent path and noise/output incidence. -/
noncomputable section
namespace XuGap.NativeSchwartz
variable {Y Seed:Type}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]
variable (sites:Seed→Finset Y)(r d0:ℝ)(anchor:Seed→Y)
variable (ha:∀s y,y∈sites s→dist (anchor s) y≤d0)

theorem actualFullSeedHaloAnchorRadius432(s:Seed)(x:Y)(hx:x∈originalFullSeedHalo851 sites r s):
    dist (anchor s) x≤500*r+d0:=by
  classical
  obtain ⟨y,hy,hxy⟩:=(Finset.mem_filter.mp hx).2
  have ht:=dist_triangle (anchor s) y x
  rw [dist_comm y x] at ht
  linarith [ha s y hy]

theorem actualFullSeedHaloAnchorAdjacentRadius432(s t:Seed)
    (h:¬Disjoint (originalFullSeedHalo851 sites r s) (originalFullSeedHalo851 sites r t)):
    dist (anchor s) (anchor t)≤1000*r+2*d0:=by
  classical
  obtain ⟨x,hx,hy⟩:=Finset.not_disjoint_iff.mp h
  have hs:=actualFullSeedHaloAnchorRadius432 sites r d0 anchor ha s x hx
  have ht:=actualFullSeedHaloAnchorRadius432 sites r d0 anchor ha t x hy
  have hj:=dist_triangle (anchor s) x (anchor t)
  rw [dist_comm x (anchor t)] at hj
  linarith

end XuGap.NativeSchwartz
#print axioms XuGap.NativeSchwartz.actualFullSeedHaloAnchorRadius432
#print axioms XuGap.NativeSchwartz.actualFullSeedHaloAnchorAdjacentRadius432
