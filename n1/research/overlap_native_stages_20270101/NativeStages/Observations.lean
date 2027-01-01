import NativeStages.Restrict
import NativeStages.Supply

/-! Record the entire joint range of subsequences, Schwinger functions, theories and operations. The last field is a set of tuples, so it also records their correlations. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}

structure Observations where
  trajectory : Trajectory
  names : Names
  generators : Set Label
  reflections : Fin 4 → Label → Label
  spacing : ℝ
  side : ℝ
  lattice : ℕ → XuGap.ActualFiniteSU2OverlapU01.Geometry
  multiplier : ℕ → ℕ → ℝ
  left : Test
  right : Test
  limits : Set ((ℕ → ℕ) × (ℕ → ℕ) × Schwinger × Mixture × Moves)

def observations (P : Programme) (op : Selection P.R → Moves) (B : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) : Observations :=
  ⟨P.tr,n,B.G,B.θ,B.a₀,X.d,X.lattice,X.Z,X.f,X.g,
    Set.range fun s : Selection P.R => (s.p,s.c,s.S,P.limit s,op s)⟩

theorem same_observations (p : Tendsto m atTop atTop) :
    observations (program P m p) (moves (P := P) p op) (notes B m) (auxiliary X p) names =
      observations P op B X names := by
  unfold observations
  congr 1
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨old P p s,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨(old P p).symm s,rfl⟩

end NativeStages

#print axioms NativeStages.same_observations
