import SeaTranslations.Law

/-! Coordinate permutations commute with the torus step after relabelling its direction and preserve its seam sign. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]

def makeSite (f : Fin 4 → Fin n) : Site n := (f 0,f 1,f 2,f 3)

omit [NeZero n] in
theorem make_coord (f : Fin 4 → Fin n) (i : Fin 4) : coord (makeSite f) i = f i := by
  fin_cases i <;> rfl

omit [NeZero n] in
theorem coord_ext {x y : Site n} (e : ∀ i, coord x i = coord y i) : x = y :=
  Prod.ext (e 0) (Prod.ext (e 1) (Prod.ext (e 2) (e 3)))

def relabel (p : Equiv.Perm (Fin 4)) (x : Site n) : Site n :=
  makeSite (fun i => coord x (p.symm i))

omit [NeZero n] in
theorem relabel_coord (p : Equiv.Perm (Fin 4)) (x : Site n) (i : Fin 4) :
    coord (relabel p x) (p i) = coord x i := by
  simp only [relabel,make_coord,Equiv.symm_apply_apply]

omit [NeZero n] in
theorem relabel_undo (p : Equiv.Perm (Fin 4)) (x : Site n) :
    relabel p.symm (relabel p x) = x := by
  apply coord_ext
  intro i
  rw [relabel,make_coord]
  exact relabel_coord p x i

def siteAxes (p : Equiv.Perm (Fin 4)) : Equiv.Perm (Site n) :=
  ⟨relabel p,relabel p.symm,relabel_undo p,relabel_undo p.symm⟩

theorem relabel_step (p : Equiv.Perm (Fin 4)) (x : Site n) (i : Fin 4) :
    relabel p (advance x i) = advance (relabel p x) (p i) := by
  apply coord_ext
  intro j
  obtain ⟨k,rfl⟩ := p.surjective j
  rw [relabel_coord]
  by_cases e : i = k
  · subst k
    rw [coord_self,coord_self,relabel_coord]
  rw [advance_coord_other _ _ _ e,advance_coord_other _ _ _ (p.injective.ne e),relabel_coord]

omit [NeZero n] in
theorem axes_seam (p : Equiv.Perm (Fin 4)) (x : Site n) (i : Fin 4) :
    spinSeam (relabel p x) (p i) = spinSeam x i := by
  rw [spinSeam,relabel_coord,spinSeam]

#print axioms XuGap.SeaTranslations.makeSite
#print axioms XuGap.SeaTranslations.make_coord
#print axioms XuGap.SeaTranslations.coord_ext
#print axioms XuGap.SeaTranslations.relabel
#print axioms XuGap.SeaTranslations.relabel_coord
#print axioms XuGap.SeaTranslations.relabel_undo
#print axioms XuGap.SeaTranslations.siteAxes
#print axioms XuGap.SeaTranslations.relabel_step
#print axioms XuGap.SeaTranslations.axes_seam

end XuGap.SeaTranslations
