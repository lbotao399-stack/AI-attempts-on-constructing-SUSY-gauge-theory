import SrgClaim

/-!
# Short distance, Theorem 5, for the native positive-time word states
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

structure PositiveTest where
  f : Test
  compact : HasCompactSupport f
  pos : ∀ x ∈ tsupport f, 0 < x 0

def scalar (S : Schwinger) (o : Ops) (W V : Label) (f g : Test) : ℂ :=
  S 2 ![o.star W,V] ![FieldNodes.theta f,g]

def states (K : Space S o) (L : Fin m → Label) (f : Fin m → PositiveTest) : Fin m → K.H :=
  fun i => K.cls [(L i,(f i).f)]

def scaledStates (K : Space S o) (T : Components n) (r : ℝ)
    (V : Fin m → Label.dim n) (f : Fin m → PositiveTest) : Fin m → K.H :=
  fun i => K.cls [(oneLabel o T (V i),move r 0 (f i).f)]

def mixed (S : Schwinger) (o : Ops) (T : Components n) (r : ℝ)
    (W V : Label.dim n) (f g : Test) : ℂ :=
  LevelReadings.words S o T ![true,false] ![W,V] ![move r 0 f,move r 0 g]

def Cross (S : Schwinger) (o : Ops) (r : ℕ → ℝ) (T : ℕ → Components n)
    (V : Fin m → Label.dim n) (f : Fin m → PositiveTest)
    (S₀ : Schwinger) (o₀ : Ops) (L : Fin m → Label) : Prop :=
  ∀ i j, Tendsto (fun q => mixed S o (T q) (r q) (V i) (V j) (f i).f (f j).f)
    atTop (𝓝 (scalar S₀ o₀ (L i) (L j) (f i).f (f j).f))

def StateClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops}, PointClauses S G o → DerivativeClause G o →
    ReflectionClauses S G o → ∀ {S₀ : Schwinger} {o₀ : Ops} {m n : ℕ} {r : ℕ → ℝ}
    {T : ℕ → Components n} {V : Fin m → Label.dim n} {f : Fin m → PositiveTest}
    {L : Fin m → Label}, (∀ q, 0 < r q) → Cross S o r T V f S₀ o₀ L →
    ∀ (K₀ : Space S₀ o₀), LinearIndependent ℂ (states K₀ L f) →
    ∀ᶠ q in atTop, ∀ K : Space S o, LinearIndependent ℂ (scaledStates K (T q) (r q) V f)

#print axioms ShortSchedule.PositiveTest
#print axioms ShortSchedule.scalar
#print axioms ShortSchedule.states
#print axioms ShortSchedule.scaledStates
#print axioms ShortSchedule.mixed
#print axioms ShortSchedule.Cross
#print axioms ShortSchedule.StateClaim
end ShortSchedule
