import Recovered.Drift

/-! Finitely many small translations suffice on each compact set of centers. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}


theorem compact_shift (a : translations z₀ D) (v : y ∈ offPeriods)
    {K : Set (MagCoord × MagCoord)} (c : IsCompact K) (b : K ⊆ offPeriods) :
    ∀ᶠ m in atTop, ∀ x ∈ K, aligned z₀ D m x y := by
  have p (x : MagCoord × MagCoord) (hx : x ∈ K) :
      ∃ U ∈ 𝓝 x, ∀ᶠ m in atTop, ∀ z ∈ U, aligned z₀ D m z y := by
    obtain ⟨U,u,h⟩ := a x (b hx)
    refine ⟨U,u,?_⟩
    filter_upwards [h,connected_shift a (b hx) v] with m e i
    exact fun z hz => (e z hz).trans i
  choose U u e using p
  obtain ⟨t,ht⟩ := c.elim_nhds_subcover' U u
  have r : ∀ᶠ m in atTop, ∀ w : t, ∀ z ∈ U w.val w.val.property, aligned z₀ D m z y :=
    eventually_all.mpr fun w => e _ w.val.property
  filter_upwards [r] with m h
  intro x hx
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
  exact h ⟨w,i⟩ x hi

structure PositivePair where
  f : MagCoord → ℝ
  g : MagCoord → ℝ
  cf : Continuous f
  cg : Continuous g
  pf : isPeriodic f
  pg : isPeriodic g
  nf : ∀ x, 0 ≤ f x
  ng : ∀ x, 0 ≤ g x
  sep : tsupport f ×ˢ tsupport g ⊆ offPeriods

def wind (p : PatchChoice) : PositivePair where
  f := unitProbe (3^p.j) 0
  g := unitProbe (3^p.j) Real.pi
  cf := unit_continuous _ _
  cg := unit_continuous _ _
  pf := unit_periodic _ _
  pg := unit_periodic _ _
  nf _ := (profile_unit _).1
  ng _ := (profile_unit _).1
  sep := spanning_away _

def tiny {δ : ℝ} {x y : MagCoord}
    (h : tsupport (cellBump δ x) ×ˢ tsupport (cellBump δ y) ⊆ offPeriods) : PositivePair :=
  ⟨_,_,(cell_smooth δ x).continuous,(cell_smooth δ y).continuous,
    cell_periodic _ _,cell_periodic _ _,cell_weight _ _,cell_weight _ _,h⟩

#print axioms XuGap.MagneticGrid.Recovered.compact_shift
#print axioms XuGap.MagneticGrid.Recovered.PositivePair
#print axioms XuGap.MagneticGrid.Recovered.wind
#print axioms XuGap.MagneticGrid.Recovered.tiny

end XuGap.MagneticGrid.Recovered
end
