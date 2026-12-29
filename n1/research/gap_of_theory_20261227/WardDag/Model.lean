import WardDag.Terms
import D4Bridge.CurrentCircles
import D4Bridge.PhysicalStress
import D4Bridge.PointLabels
import XuGap.SurfaceCircles

/-!
# A theory of `SYM` in upstream's types

DRAFT. `Model T` is upstream's `ContinuumSector` with its multiplet and chart, pinned to the data of `T` by explicit
equations. `Frame M` adds the spin action. Conventions (from `Adapter.lean`, checked by hand):
upstream's `Q_i = √(2/a) ε_{ij} Q̄_j`, `bar_i = -√(2/a) ε_{ij} Q_j`, and its undotted index is our dotted one. So its
`bar 1` is a multiple of our `Q_0`, its scalar is our `φb`, its spin matrix of `A` is `conj A`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT

instance : MeasurableSpace SL2 := borel SL2
instance : BorelSpace SL2 := ⟨rfl⟩

namespace Ward
variable (T : Theory)

/-- The field of `V + z · 1`. -/
def ext : (T.L × ℂ) →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ T.U.smooth :=
  T.field.coprod (LinearMap.toSpanSingleton ℂ _
    ((SchwartzMap.integralCLM ℂ (volume : Measure E4)).toLinearMap.smulRight (1 : Module.End ℂ T.U.smooth)))

/-- Upstream's label space: our labels and the identity, modulo combinations that act as zero. -/
abbrev Lab := (T.L × ℂ) ⧸ LinearMap.ker (ext T)
/-- The class of `V + z · 1`. -/
def lab (V : T.L) (z : ℂ) : Lab T := Submodule.Quotient.mk (V, z)

/-- Even part for `false`, odd part for `true`. -/
def part (p : Bool) (V : T.L) : T.L := (1 / 2 : ℂ) • (V + (if p then -1 else 1 : ℂ) • T.par V)

/-- Real test functions, the index set of upstream's real multiplets. -/
abbrev RealTest := {f : Test // ∀ x, conj (f x) = f x}

/-- Upstream's momentum is the lower one: its `U(x)` is `exp i(x⁰p₀ + x·p)`, ours is `exp i(x⁰p⁰ - x·p)`. -/
def lowMomentum (p : E4) : XuGap.FourMomentum :=
  ((XuGap.splitPosition p).1, -(XuGap.splitPosition p).2)

/-- The joint spectral calculus of `T` in upstream's type. -/
structure Base where
  K : T.U.Calculus
  J : XuGap.JointSpectrum T.H
  read : ∀ f, XuGap.BoundedSymbol f → J.read f = K.read fun p => f (lowMomentum p)
  measure : ∀ v, J.μ v = (K.μ v).map lowMomentum
  smooth : J.resolution.smooth = T.U.smooth
  trans : ∀ x v, J.U (XuGap.splitPosition x) v = T.U.trans x v

/-- `T` in upstream's types. The unitaries `U(x)`, `U(A)`, the smooth vectors, the vacuum and all smeared fields are
those of `T`. -/
structure Model extends Base T where
  Z : XuGap.ContinuumSector J SL2 (Bool × Lab T)
  lor : ∀ A v, (Z.action.motion A).W v = T.U.lor A v
  position : ∀ A x, Z.action.position A x = lorentz A x
  vacuum : (Z.fields.vacuum : T.H) = T.Ω
  grade : ∀ v, Z.fields.grade.sign v = T.U.lor (-1) v
  /-- The parity of a name is its first entry, also when the field is zero (without this, T5 is false: reader E). -/
  parity : ∀ i, Z.fields.parity i = i.1
  Q : ∀ i (v : J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
    (Z.fields.susy.Q i v : T.H) = ((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • (T.Qb j u : T.H)
  bar : ∀ i (v : J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
    (Z.fields.susy.bar i v : T.H) = -((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • (T.Q j u : T.H)
  F : XuGap.PointMultiplet Z.fields.susy (Lab T) RealTest
  smear : ∀ f p V z (v : J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
    (F.smear f p (lab T V z) v : T.H) = ext T (part T p V, if p then 0 else z) f.1 u
  C : XuGap.MultipletChart Z F
  label : ∀ p v, C.label p v = (p, v)
  test : ∀ (f : Test) x, f x = (C.test f).1.1 x + I * (C.test f).2.1 x
  /-- The scalar of the multiplet is `φb`. -/
  scalar : ∀ f (v : J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u → ((F.fz f).scalar v : T.H) = T.field T.φb f.1 u
  /-- Upstream's current is a real multiple of our axial current with both indices lowered. -/
  c : ℝ
  c_ne : c ≠ 0
  current : ∀ i j, F.J i j = lab T ((c : ℂ) • ∑ β', ∑ β, (eps i β' * eps j β) • T.bi T.R β β') 0
  /-- `B*` is the top component of a field of undotted spin 2. -/
  top : ∃ B ∈ T.dim 8, F.Bstar = lab T B 0 ∧
    (∀ (z : ℂ) (A : SL2), A.1 = !![z, 0; 0, z⁻¹] → ∀ D, T.rot (A, D) B = z ^ 4 • B) ∧
    ∀ (t : ℂ) (A : SL2), A.1 = !![1, t; 0, 1] → T.rot (A, 1) B = B

variable {T}
/-- `s`, the label of upstream's scalar. -/
def Model.s (_ : Model T) : Lab T := lab T T.φb 0
/-- `l`, the label of the identity. -/
def Model.one (_ : Model T) : Lab T := lab T 0 1

/-- Spin action, label action and parity of labels. -/
structure Frame (M : Model T) where
  B : XuGap.SpinKinematics M.Z.action
  matrix : ∀ (A : SL2) u, B.matrix A u = (A.1.map conj) *ᵥ u
  R : XuGap.PointLorentz M.C B
  act : ∀ (A A' : SL2) V z, A'.1 = A.1.map conj → R.act A (lab T V z) = lab T (T.rot (A, A') V) z
  P : XuGap.PointParity R
  sign : ∀ V z, P.sign (lab T V z) = lab T (T.par V) z

/-- The generator of a dotted torus on upstream's labels. It is unique, by `act`. -/
structure Hook (M : Model T) where
  W : XuGap.PointRotation (M.F.rightHook.q (XuGap.spinUnit 1))
  act : ∀ (g : ℝ → SL2), (∀ t, (g t).1 = !![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)]) →
    ∀ V z (ℓ : Lab T →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (lab T (T.rot (1, g t) V) z)) (ℓ (W.act (lab T V z))) 0

/-- Probes as lists of functionals; a list reads its head and the tail keeps the old probe. With these the exact
identities of `MeanWard` and `AngularMotion` follow from the limits (compiled: `ward_gap/ExactTests.lean`). -/
def probes (V : Type) [AddCommGroup V] [Module ℂ V] : XuGap.Separated (List (Module.Dual ℂ V)) V where
  eval l := l.headD 0
  detects h := by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f => ?_
    simpa [sub_eq_zero] using h [f]

/-- The averaged expansion of `φb` with the fields of the multiplet, at distance `exp (-t)`, in upstream's types. -/
structure Words {M : Model T} (Fr : Frame M) (Hk : Hook M) where
  n : ℕ
  m : ℕ
  hn : 10 ≤ n
  hm : 10 ≤ m
  S : T.ShortDistance n m
  c : ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ
  D : ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L
  mean : S.IsMean c D
  Φ : XuGap.AngularWord (probes (Lab T)) Unit
  L : XuGap.FinitePart
  X : XuGap.ChiralProduct Fr.P Hk.W M.s M.one Φ L
  word : ∀ᶠ t in atTop, Φ.localSum () t =
    lab T (D (Real.exp (-t)) T.φb T.φb) (c (Real.exp (-t)) T.φb T.φb)
  coeff : ∀ᶠ t in atTop, ∀ μ, X.mean.coeff t (lab T (T.abar μ) 0) =
    lab T (D (Real.exp (-t)) (T.abar μ) T.φb + D (Real.exp (-t)) T.φb (T.abar μ)) 0

end Ward
end GoT
