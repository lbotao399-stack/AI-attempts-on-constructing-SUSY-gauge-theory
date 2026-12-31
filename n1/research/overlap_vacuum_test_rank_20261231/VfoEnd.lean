import VfoReverse

/-!
# A zero ordered slot is a null label, including equal-time pairs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

theorem boundary (pt : PointClauses S G o) (f : First G V)
    (W : Label) (x : Fin 2 → E4) (hx : Injective x) (e : x 0 0 = x 1 0) :
    G 2 x ![V,W] = 0 := by
  let y (t : ℝ) : Fin 2 → E4 := fun i => x i + (t * i.val) • e0
  have y0 : y 0 = x := by funext i; simp [y]
  have yc : Continuous y := by fun_prop
  have c : ContinuousAt (fun z => G 2 z ![V,W]) (y 0) := by
    rw [y0]
    exact (pt.smooth 2 _).continuousOn.continuousAt
      ((LatticeDag.Xi.injective_open 2).mem_nhds hx)
  have lim := (c.comp (f := y) yc.continuousAt).tendsto
  simp only [Function.comp,y0] at lim
  refine tendsto_nhds_unique (lim.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (f W (y t) (by simpa [y,e0,e] using (show 0 < t from ht))).symm

theorem first_null : FirstClaim := by
  intro S G o M pt rot b V f
  apply pairNull_le pt rot b
  intro W x hx
  rcases lt_trichotomy (x 0 0) (x 1 0) with h|h|h
  · exact f W x h
  · exact boundary pt f W x hx h
  · exact backwards rot b f W x h

#print axioms VacuumTestsFree.boundary
#print axioms VacuumTestsFree.first_null
end VacuumTestsFree
