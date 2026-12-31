import SrsPair
import SrgEnd
import SrbEnd

/-!
# Independent reference states give independent states eventually in every realization
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling SmoothProfiles LevelReadings
variable {m n : ℕ} {S : Schwinger} {G : Points} {o : Ops} {r x : ℕ → ℝ}

theorem read_mixed (pt : PointClauses S G o) (der : DerivativeClause G o)
    (rf : ReflectionClauses S G o) (K : Space S o) (T : Components n)
    {r : ℝ} (hr : 0 < r) (W V : Label.dim n) (f g : PositiveTest) :
    ⟪K.cls [(oneLabel o T W,move r 0 f.f)],K.cls [(oneLabel o T V,move r 0 g.f)]⟫_ℂ =
      mixed S o T r W V f.f g.f := by
  have e : (fun i : Fin 2 => LevelReadings.test (![true,false] i) (![move r 0 f.f,move r 0 g.f] i)) =
      ![FieldNodes.theta (rescale hr f).f,(rescale hr g).f] := by
    funext i; fin_cases i <;> rfl
  have l : (fun i : Fin 2 => label o (![true,false] i) (oneLabel o T (![W,V] i))) =
      ![o.star (oneLabel o T W),(oneLabel o T V : Label)] := by
    funext i; fin_cases i <;> rfl
  have t := expansion pt rf der T ![true,false] ![W,V] ![move r 0 f.f,move r 0 g.f]
    (by rw [e]; exact time_pair _ _)
  rw [e,l] at t
  exact (scalar_eq K (oneLabel o T W) (oneLabel o T V) (rescale hr f) (rescale hr g)).trans t

theorem state_limit : StateClaim := by
  intro S G o pt der rf S₀ o₀ m n r T V f L p a K₀ h
  let A : ℕ → Matrix (Fin m) (Fin m) ℂ := fun q =>
    Matrix.of fun i j => mixed S o (T q) (r q) (V i) (V j) (f i).f (f j).f
  have t := det_limit (A := A) (B := gram (states K₀ L f)) (by
    intro i j
    simp only [gram,Matrix.of_apply,states,scalar_eq]
    exact a i j)
  filter_upwards [t.eventually_ne ((independent_iff _).mp h)] with q l K
  have e : gram (scaledStates K (T q) (r q) V f) = A q := by
    ext i j : 2
    exact read_mixed pt der rf K (T q) (p q) (V i) (V j) (f i) (f j)
  rw [independent_iff,e]
  exact l

#print axioms ShortSchedule.read_mixed
#print axioms ShortSchedule.state_limit
end ShortSchedule
