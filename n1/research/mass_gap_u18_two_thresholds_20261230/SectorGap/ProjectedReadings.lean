import SectorGap.Registered
import SectorGap.ProjectedMatch

/-!
# Same chart and same Wilson table, with no prescribed correction

The only changed entries in the analytic data are the correction
and the list of scalar tests used to justify it. All spectator,
site, covariance, collision and surface estimates are retained.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Ward XuGap XuGap.NativeSchwartz Set

namespace SectorGap
open CompactChart

local instance : CompactSpace UnitSphere₃ := sphere_compact
local instance (d : ℕ) : FiniteDimensional ℂ (AngularHilbert d) := angularHilbert_finite d
local instance : CompactSpace PoleAngles := poleAngles_compact

variable {T : Theory} (h : SYM T) (A : Continuum T)

structure ProjectedReadings (h : SYM T) (A : Continuum T) where
  I : Type
  probes : SmoothSpectators (chart A.M h) I
  site : SiteData I (Lab T)
  tests : SeparatedTests (parity A.M h A.Fr)
    (probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h)) site
  turns : ExteriorTurns (lorentz A.M h A.Fr) A.B
    (probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h)) site
  m : ℕ
  d : ℕ
  win : TensorWindow A.B m
  rows : PolynomialRows (Lab T) d m
  spaces : (turns.orbit (A.tensor h) win).testSpaces
  full : win.contains (A.special h) A.M.s
  cov : EuclideanRows (parity A.M h A.Fr) win rows
  residual : A.residual
    (probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h))
    (rows.table.extend win.read)
  err : CollisionList (A.special h) A.M.s (win.poleEstimate (lorentz A.M h A.Fr)
    (probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h)) site rows)
  surface : SurfaceRemainders (A.special h) (cartesianModes d) (rows.table.extend win.read) A.M.s

theorem ProjectedReadings.supply (w : ProjectedReadings h A) :
    Nonempty (Readings h A) := by
  obtain ⟨D,K,_,size,k,t⟩ := Continuum.supply _ _ _ w.residual
  exact ⟨⟨w.I,w.probes,w.site,w.tests,w.turns,w.m,w.d,w.win,w.rows,w.spaces,w.full,w.cov,
    D,K,size,k,t,w.err,w.surface⟩⟩

theorem Readings.project (w : Readings h A) : Nonempty (ProjectedReadings h A) :=
  ⟨⟨w.I,w.probes,w.site,w.tests,w.turns,w.m,w.d,w.win,w.rows,w.spaces,w.full,w.cov,
    A.of_comparison _ _ w.enough w.limit,w.err,w.surface⟩⟩

theorem projected_iff : Nonempty (ProjectedReadings h A) ↔ Nonempty (Readings h A) :=
  ⟨fun ⟨w⟩ => ProjectedReadings.supply h A w,fun ⟨w⟩ => Readings.project h A w⟩

end SectorGap

#print axioms SectorGap.ProjectedReadings.supply
#print axioms SectorGap.Readings.project
#print axioms SectorGap.projected_iff
