import ActualChronologicalProjectedSelectedWindow432
import ActualCompoundSelectedRowsWindows432

/-! The actual first compound Windows full carrier is the physical
FineCol itself. No independently supplied G→site map: coordinate
basepoint is its actual stored fine link, projected through the true
compound parent. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.MagneticGrid XuGap.Sprint19
open scoped BigOperators

variable (N M:ℕ+) (L:ℕ) (cutN:Paper.Lattice N)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed V C R : Type}[Fintype Seed][Fintype R]
variable (D:V→ActualOutputDecoratedRead N M)(p:V→C)
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:FineLink N→Bool)(radius:ℕ)

def actualCompoundPhysicalJoinedWindow
    (owner:ActiveCol N M L sites cutN r tree→V)
    (hp:∀v u,p v=p u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀i g,g∈(compoundWindows N M L sites cutN r tree radius).patch i→
      g.1.1∈(D (owner i)).fine.windowReads):
    OriginalJoinedWindowSupport944 (compoundWindows N M L sites cutN r tree radius) C:=
  actualProjectedSelectedJoinedWindow N M L cutN D p
    (fun g:FineCol N=>g.1.1) (compoundWindows N M L sites cutN r tree radius) owner hp hW

theorem actualCompoundPhysicalCovarianceNoCross
    (A:Rows (FineCol N) R)(owner:ActiveCol N M L sites cutN r tree→V)
    (hp:∀v u,p v=p u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀i g,g∈(compoundWindows N M L sites cutN r tree radius).patch i→
      g.1.1∈(D (owner i)).fine.windowReads)
    (i j:ActiveCol N M L sites cutN r tree)(hne:p (owner i)≠p (owner j)):
    (compoundWindows N M L sites cutN r tree radius).cov A i j=0:=
  originalActualJoinedCovarianceZero944 _
    (actualCompoundPhysicalJoinedWindow N M L cutN D p sites r tree radius owner hp hW) A i j hne

#print axioms actualCompoundPhysicalCovarianceNoCross
end Step17Source.Occupied.HardTwo
