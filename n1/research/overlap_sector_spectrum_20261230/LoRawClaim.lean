import LoReflectClaim

/-!
# One plane of Euclidean words before projection
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory MixedVacuum LorentzCorner LorentzGerm LorentzReflect
namespace LorentzRaw

/-- The real coordinate is Euclidean time. The imaginary coordinate is the
third spatial direction. The other two coordinates are immaterial. -/
def phase (s : ℝ) : ℂ := Complex.exp ((s:ℂ) * Complex.I)

structure Words (T : Theory) (W : Type) where
  val : W → T.H
  turn : ℝ → W → W
  shift : ℂ → W → W
  mirror : W → W
  odd : W → Bool
  foot : W → Set ℂ
  kernel : W → W → ℂ

variable {T : Theory} {W : Type}

/-- Only the values of words on this half space are used. -/
def Positive (P : Words T W) (w : W) : Prop := ∀ z ∈ P.foot w, 0 < z.re

/-- Rigid motions, reflection, and a support estimate for each homogeneous word. -/
structure Motions (P : Words T W) : Prop where
  bounded (w : W) : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ P.foot w, ‖z‖ < B
  turn_foot (s : ℝ) (w : W) : P.foot (P.turn s w) ⊆ (fun z => phase s * z) '' P.foot w
  shift_foot (a : ℂ) (w : W) : P.foot (P.shift a w) ⊆ (fun z => a + z) '' P.foot w
  mirror_foot (w : W) : P.foot (P.mirror w) ⊆ (fun z => -conj z) '' P.foot w
  turn_zero (w : W) : P.turn 0 w = w
  turn_add (s t : ℝ) (w : W) : P.turn s (P.turn t w) = P.turn (s+t) w
  shift_zero (w : W) : P.shift 0 w = w
  shift_add (a b : ℂ) (w : W) : P.shift a (P.shift b w) = P.shift (a+b) w
  interchange (s : ℝ) (a : ℂ) (w : W) :
    P.turn s (P.shift a w) = P.shift (phase s * a) (P.turn s w)
  reflected (s : ℝ) (w : W) : P.mirror (P.turn s w) = P.turn (-s) (P.mirror w)
  parity (a : ℂ) (w : W) : P.odd (P.shift a w) = P.odd w
  spin (w : W) : Positive P w →
    P.val (P.turn (2*Real.pi) w) = if P.odd w then -P.val w else P.val w

/-- The two-word kernel only needs simultaneous rotation invariance on
separated supports, and a scalar continuity condition at the identity. -/
structure Functional (P : Words T W) (K : ℝ → T.H →L[ℂ] T.H) : Prop where
  pair (v w : W) : Positive P v → Positive P w →
    ⟪P.val v,P.val w⟫_ℂ = P.kernel (P.mirror v) w
  rotate (v w : W) (s : ℝ) : Disjoint (P.foot v) (P.foot w) →
    P.kernel (P.turn s v) (P.turn s w) = P.kernel v w
  regular (w : W) : Positive P w →
    ContinuousAt (fun s => P.kernel (P.mirror w) (P.turn s w)) 0
  translate (w : W) (a : ℂ) : Positive P w → 0 ≤ a.re →
    P.val (P.shift a w) = T.U.trans (EuclideanSpace.single 3 a.im) (K a.re (P.val w))

/-- The small analytic family is independent of the moving word and the center.
No simultaneous radius for its members is assumed. -/
def Small (P : Words T W) (w : W) : Prop :=
  Positive P w ∧ ∃ r : ℝ, 0 < r ∧ ∃ V : ℂ → T.H, DifferentiableOn ℂ V (Metric.ball 0 r) ∧
    ∀ t : ℝ, |t| < r → Positive P (P.turn t w) ∧ V t = P.val (P.turn t w) ∧
      V (-(t:ℂ) * Complex.I) = T.U.lor (boost t) (P.val w)

def Total (P : Words T W) : Prop :=
  Dense ((Submodule.span ℂ (P.val '' {w | Small P w})) : Set T.H)

/-- A time shift followed by a full turn about the shifted center. -/
def circle (P : Words T W) (w : W) (c t : ℝ) := P.shift c (P.turn t w)

def CircleClaim : Prop :=
  ∀ {T : Theory} {W : Type} {K : ℝ → T.H →L[ℂ] T.H} {P : Words T W},
    Motions P → Functional P K → Total P → ∀ w, Positive P w → ∃ c : ℝ, 0 < c ∧
      (∀ t, Positive P (circle P w c t)) ∧
      Recenter T K (P.val w) (P.val (circle P w c 0)) ∧
      ReflectPatch T K (fun t => P.val (circle P w c t))

def OddClaim : Prop :=
  ∀ {T : Theory} {W : Type} {K : ℝ → T.H →L[ℂ] T.H} {P : Words T W},
    Motions P → Functional P K → Total P → Heat T K →
    ∀ E, Projection T E → ∀ w, Positive P w → P.odd w = true → E (P.val w) = 0

def RawGroup : Prop :=
  ∀ {T : Theory} {W : Type} {K : ℝ → T.H →L[ℂ] T.H} {P : Words T W},
    Motions P → Functional P K → Total P → Heat T K →
    Invariant T ∧ (Seed T → Covariant T → Central T)

#print axioms LorentzRaw.phase
#print axioms LorentzRaw.Words
#print axioms LorentzRaw.Positive
#print axioms LorentzRaw.Motions
#print axioms LorentzRaw.Functional
#print axioms LorentzRaw.Small
#print axioms LorentzRaw.Total
#print axioms LorentzRaw.circle
#print axioms LorentzRaw.CircleClaim
#print axioms LorentzRaw.OddClaim
#print axioms LorentzRaw.RawGroup
end LorentzRaw
