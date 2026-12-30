import PhysicalSector.Interaction
import PhysicalSector.Precision
import LatticeDag.Split.Fields.ATrans

/-! Keep the box limits at each sufficiently large period. This step
uses Ordered.near_massZero before it is weakened to the iterated Tiny
statement. The exact massless fields are D.R. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag
open LatticeGap.Xi (Auxiliary)
open scoped Topology
namespace PhysicalSector

variable {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    {s : Selection P.R}

theorem compare_mass (h : Inputs P E D X n o) {k : ℕ} (V : Fin k → Label)
    {f : Fin k → Test} (hf : TimeOrdered f) :
    ∀ᶠ i in atTop, Tendsto (fun N => P.R.corr i N V f - D.R.corr i N V f) atTop (𝓝 0) := by
  have c := h.renorm.conventions
  have z := fun i N V (a : ℂ) f => (c.linear i N V).map_smul a f
  have q := Ordered.near_massZero (LatticeMap.vacuumNonzero P) (Ordered.vac_zero P)
    c.span (Ordered.tiedScalar_smul P.R D z) z (plain h).mass (Ordered.bounded_many (plain h).many)
  have r := q (List.ofFn fun j => (V j, f j))
    ((LatticeDag.Xi.sepA_tests _).mpr (LatticeDag.Split.sp_of_ordered hf))
  simpa only [LatticeDag.Xi.corrA_ofFn] using r

theorem same_boxes (h : Inputs P E D X n o) (s : Selection P.R) {k : ℕ}
    (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) {box : ℕ → ℂ} :
    (∀ᶠ i in atTop, Tendsto (fun N => P.R.corr (s.p i) (s.c N) V f) atTop (𝓝 (box i))) ↔
    (∀ᶠ i in atTop, Tendsto (fun N => D.R.corr (s.p i) (s.c N) V f) atTop (𝓝 (box i))) := by
  have e := s.hp.tendsto_atTop.eventually (compare_mass h V hf)
  constructor
  · intro a
    filter_upwards [a, e] with i hi eq
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using
      hi.sub (eq.comp s.hc.tendsto_atTop)
  · intro a
    filter_upwards [a, e] with i hi eq
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (eq.comp s.hc.tendsto_atTop).add hi

theorem massless_limit (h : Inputs P E D X n o) (s : Selection P.R) :
    LimitIs (D.R.sub s.p s.c s.hp s.hc) s.S := by
  obtain ⟨box, conv⟩ := s.limit
  refine ⟨box, fun k V f hf => ?_⟩
  obtain ⟨a, b⟩ := conv k V f hf
  exact ⟨(same_boxes h s V hf).mp a, b⟩

theorem massless_lattice (h : Inputs P E D X n o) (s : Selection P.R) {v : Vacua}
    (r : IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v) :
    IsLatticeLimit (D.R.sub s.p s.c s.hp s.hc) v := by
  obtain ⟨box, conv⟩ := r.converges
  refine { r with converges := ⟨box, fun k V f hf => ?_⟩ }
  obtain ⟨a, b⟩ := conv k V f hf
  exact ⟨(same_boxes h s V hf).mp a, b⟩

theorem massless_typical (h : Inputs P E D X n o) (s : Selection P.R) {v : Vacua}
    (r : IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v) (sg : Signed v s.S) :
    Typical (D.R.sub s.p s.c s.hp s.hc) v :=
  typical (massless_limit h s) (massless_lattice h s r) sg

#print axioms PhysicalSector.compare_mass
#print axioms PhysicalSector.same_boxes
#print axioms PhysicalSector.massless_limit
#print axioms PhysicalSector.massless_lattice
#print axioms PhysicalSector.massless_typical
end PhysicalSector
