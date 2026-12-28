import XuGap.MovingSite

/-!
# Three ordered two-site fields in physical units

N and M here have the normalization for differentiation in radius.
For differentiation in log radius both acquire the same factor r.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {u z : WeylPair} {s a d b : V}

variable (A : MovingSite F x u z s a d b) {r c : ℝ}

def MultipletChart.lineW (x : Spatial) (s a : V) (r c : ℝ) :=
  C.linePair physicalUnit x (-x) a s r c + C.linePair physicalUnit x (-x) s a r c

def MultipletChart.lineN (x : Spatial) (s d : V) (r c : ℝ) :=
  C.linePair physicalUnit x (-x) d s r c - C.linePair physicalUnit x (-x) s d r c

def MultipletChart.lineM (x : Spatial) (s a d b : V) (r c : ℝ) :=
  C.linePair physicalUnit x (-x) b s r c - C.linePair physicalUnit x (-x) s b r c +
    (C.linePair physicalUnit x (-x) d a r c + C.linePair physicalUnit x (-x) a d r c)

theorem MultipletChart.lineW_eq (h : r • x ≠ r • (-x)) (s a : V) (c : ℝ) :
    C.lineW x s a r c =
      C.pair physicalUnit h a s c + C.pair physicalUnit h s a c := rfl

theorem MultipletChart.lineN_eq (h : r • x ≠ r • (-x)) (s d : V) (c : ℝ) :
    C.lineN x s d r c =
      C.pair physicalUnit h d s c - C.pair physicalUnit h s d c := rfl

theorem MultipletChart.lineM_eq (h : r • x ≠ r • (-x)) (s a d b : V) (c : ℝ) :
    C.lineM x s a d b r c =
      C.pair physicalUnit h b s c - C.pair physicalUnit h s b c +
        (C.pair physicalUnit h d a c + C.pair physicalUnit h a d c) := rfl

def MultipletChart.lineSlope (h : r • x ≠ r • (-x)) (s a : V) (c : ℝ) :=
  let j := C.pair physicalUnit h
  let t := F.speed physicalUnit x
  (j (t a) s c - j a (t s) c) + (j (t s) a c - j s (t a) c)

include A in
theorem MovingSite.slope (h : r • x ≠ r • (-x)) (c : ℝ) :
    HasDerivAt (fun t => C.lineW x s a t c) (C.lineSlope h s a c) r :=
  (C.opposite_motion A.current A.scalar h c).add
    (C.opposite_motion A.scalar A.current h c)

#print axioms XuGap.MultipletChart.lineW_eq
#print axioms XuGap.MultipletChart.lineN_eq
#print axioms XuGap.MultipletChart.lineM_eq
#print axioms XuGap.MovingSite.slope

end XuGap
