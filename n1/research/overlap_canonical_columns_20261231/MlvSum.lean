import MlvForm

/-!
# The unscaled matrix basis works simultaneously at each scale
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

theorem sum_form (pt : PointClauses S G o) (hr : 0 < r) (P : Fin m → Probe w)
    (L : Label.dim n →ₗ[ℂ] Label) (W V : Label.dim n) :
    twoTest S o P r (L W) (L V) = SectorMoments.form (SectorMoments.labels n)
      (fun i j => twoTest S o P r (L (SectorMoments.labels n i)) (L (SectorMoments.labels n j)))
        W V := by
  unfold twoTest
  conv_lhs =>
    enter [2,i]
    rw [sesquilinear pt (ordered_two hr (P i)) L W V]
  unfold SectorMoments.form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]

theorem from_basis (pt : PointClauses S G o) (rf : ReflectionClauses S G o)
    (der : DerivativeClause G o) {A : Width n → Width n → ℂ}
    (e : ∀ i j, Tendsto (LevelReadings.second S o P a i j) atTop (𝓝 (A i j)))
    (W V : Label.dim n) :
    Tendsto (fun q => twoTest S o P (a.r q) (oneLabel o (a.T q) W) (oneLabel o (a.T q) V))
      atTop (𝓝 (SectorMoments.form (SectorMoments.labels n) A W V)) := by
  let f := SectorMoments.labels n
  unfold SectorMoments.form
  refine (tendsto_finset_sum Finset.univ (fun i _ => tendsto_finset_sum Finset.univ (fun j _ =>
    (tendsto_const_nhds (x := conj (f.repr W i))).mul
      ((tendsto_const_nhds (x := f.repr V j)).mul (e i j))))).congr ?_
  intro q
  let L := (Label.dim n).subtype.comp (oneLabel o (a.T q))
  change _ = twoTest S o P (a.r q) (L W) (L V)
  rw [sum_form pt (a.pos q) P L W V]
  unfold SectorMoments.form
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [LevelReadings.second,← LevelReadings.pair pt rf der _ _ _ _ (a.pos q)]
  rfl

#print axioms MeanScaling.sum_form
#print axioms MeanScaling.from_basis
end MeanScaling
