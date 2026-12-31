import MlvSum

/-!
# Realize the native level statement with the same maps and the same dilated profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open SmoothProfiles LevelReadings VacuumTestsFree LocalVacuumTests
open SectorMoments (Width Counts)
open Function
variable {S : Schwinger} {G : Points} {o : Ops}
variable {n m : ℕ} {w : Window} {r : ℝ} {a : Levels n} {P : Fin m → Probe w}

theorem dilation (hr : 0 < r) (f : Probe w) (x : E4) :
    move r 0 f.f (r • x) = f.f x := by
  rw [move_apply hr,inv_smul_smul₀ hr.ne',zero_smul,sub_zero]

theorem above (f : Probe w) (x : E4) (h : x ∈ tsupport f.f) : 0 < x 0 :=
  w.pos.trans_le (f.times x h).1

theorem above_scaled (hr : 0 < r) (f : Probe w) (x : E4)
    (h : x ∈ tsupport (move r 0 f.f)) : 0 < x 0 := by
  have t := w.pos.trans_le (moves_in hr 0 f h).1
  rw [sub_zero] at t
  simpa [hr.ne'] using mul_pos hr t

theorem entry (pt : PointClauses S G o) (rf : ReflectionClauses S G o)
    (der : DerivativeClause G o) (T : Components n) (W V : Label.dim n)
    (hr : 0 < r) (f : Probe w) :
    S 2 (PointProfiles.pairLabels o (oneLabel o T W) (oneLabel o T V)) (twice r f) =
    ∑ α ∈ multi n, ∑ β ∈ multi n, S 2 ![o.star (T α W), (T β V : Label)]
      ![FieldNodes.theta (pd α (move r 0 f.f)), pd β (move r 0 f.f)] := by
  have t := two_level pt rf der T W V (move_compact hr 0 f.compact) (above_scaled hr f)
  rw [LevelReadings.turn hr,neg_zero] at t
  exact t

theorem native_level {P : Programme} {E : Euclid P} (pt : PointFunctions P E)
    (der : Derivatives P E) (rf : ReflectionPositivity P E)
    (h : ∀ s : Selection P.R, Mean s.S (E.o s)) : FreeLimitLevel P E := by
  intro s n
  obtain ⟨a,m,w,Q,A,k,e⟩ := h s n
  refine ⟨a.r,a.T,m,fun i => (Q i).f,fun q i => move (a.r q) 0 (Q i).f,
    SectorMoments.form (SectorMoments.labels n) A,a.pos,a.zero,a.size,
    fun i => ⟨(Q i).compact,above _⟩,fun q i => dilation (a.pos q) _,?_,k⟩
  intro V W
  refine (from_basis (pt s) (rf s) (der s) e W V).congr fun q => ?_
  exact Finset.sum_congr rfl fun i _ => entry (pt s) (rf s) (der s) (a.T q) W V (a.pos q) (Q i)

#print axioms MeanScaling.dilation
#print axioms MeanScaling.above
#print axioms MeanScaling.above_scaled
#print axioms MeanScaling.entry
#print axioms MeanScaling.native_level
end MeanScaling
