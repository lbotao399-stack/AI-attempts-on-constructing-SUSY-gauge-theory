import SectorGap.DipoleSide

/-!
# One dipole for the full null test

An arbitrary inhomogeneous label can be tested at one pair of
distinct points. Rotation in the spatial half space does not
require identifying the lifted quarter turn with its lattice action.
-/

noncomputable section
open scoped Topology
open Filter Function GoT LatticeGap LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Split
namespace SectorGap.Dipole
open Point

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem tied (pt : PointClauses S G o) {V : Label} (h : early G V)
    {x : Fin 2 → E4} (hx : Injective x) (time : x 0 0 = x 1 0) (W : Label) :
    G 2 x ![V,W] = 0 := by
  let y (t : ℝ) : Fin 2 → E4 := fun j => x j + (t * j.val) • e0
  have y0 : y 0 = x := by funext j; simp [y]
  have yc : Continuous y := by fun_prop
  have c : ContinuousAt (fun x => G 2 x ![V,W]) (y 0) := by
    rw [y0]
    exact (pt.smooth 2 _).continuousOn.continuousAt ((injective_open 2).mem_nhds hx)
  have a := (c.comp (f := y) yc.continuousAt).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [Function.comp,y0] at a
  refine tendsto_nhds_unique a (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h W (y t) (by simpa [y,e0,time] using (show 0 < t from ht))).symm

theorem all_pairs (B : Built S G o M) (pt : PointClauses S G o) (rot : RotationClauses G o)
    {U : Label} (z : side G U) : U ∈ pairNull G := by
  intro W x hx
  rcases lt_trichotomy (x 0 0) (x 1 0) with lt|eq|gt
  · exact positive_side B z W x lt
  · exact tied pt (positive_side B z) hx eq W
  rw [← reverse rot U W hx]
  exact negative_side B rot z _ _ (neg_lt_neg gt)

theorem null_of_early (B : Built S G o M) (pt : PointClauses S G o) (rot : RotationClauses G o)
    {V : Label} (h : early G V) : V ∈ null G := by
  obtain ⟨A,C,k⟩ := move_side rot h
  have m := rot.null_rot (A,C) _ (pairNull_le pt rot B (all_pairs B pt rot k))
  rwa [rot_inv] at m

theorem zero_iff (B : Built S G o M) (pt : PointClauses S G o) (rot : RotationClauses G o)
    (r : ReflectionClauses S G o) (tr : TranslationClause G) (V : Label) :
    reading G o V = 0 ↔ V ∈ null G := by
  refine ⟨fun h => null_of_early B pt rot (early_of_zero B r tr h),?_⟩
  intro h
  have m := h 2 0 ![V,o.star V] (axis (-1) 1) (AxisTest.apart (by norm_num))
  rw [update_head2] at m
  exact m

theorem one_reading (B : Built S G o M) (pt : PointClauses S G o) (rot : RotationClauses G o)
    (r : ReflectionClauses S G o) (tr : TranslationClause G) (V W : Label) :
    reading G o (V - W) = 0 ↔ M.read V = M.read W :=
  (zero_iff B pt rot r tr _).trans (null_iff B _ _)

end SectorGap.Dipole

#print axioms SectorGap.Dipole.tied
#print axioms SectorGap.Dipole.all_pairs
#print axioms SectorGap.Dipole.null_of_early
#print axioms SectorGap.Dipole.zero_iff
#print axioms SectorGap.Dipole.one_reading
