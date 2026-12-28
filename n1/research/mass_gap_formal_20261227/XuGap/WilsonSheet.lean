import XuGap.WilsonIdentity
import XuGap.WilsonStabilizer
import XuGap.SpacelikeInputs

/-!
# Restriction of the very same directional coefficients to the spatial ray

The spectral trace concerns the two physical current products.
The Euclidean mean, separated displacement and boost properties
are consequences of the ordered OPE and the Ward laws.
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

variable {C} {u z : WeylPair} {s l v w a b : V} {t : ℝ}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
attribute [local instance] sphere_compact
variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [Fintype α]
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (p₀ : ProbeWard P P₀ L) (hu : spinRay u 0 = 1)
variable (O : WilsonTable E V)
variable {A O Y} (d : OrderedOPE Y A O P₀ L s)
variable (tr : AngularTranslation ρ G F L)
variable {W : PointRotation (F.rightHook.q (spinUnit 1))}
    {K : OrbitalLift A B} {D : LeftCasimir P W} {r : RestAxes B u}
    {j : Fin O.n} {g : Λ} {b₀ c₀ : ℂ} {ξ : Momentum → V}
variable (H₀ : WilsonAction P W K O) (hs : ∀ g, R.act g s = s)
    (hl : ∀ g, R.act g l = l)
variable (r)
variable (T : CapLift Z.action)
variable (h : R.Weights) {ω : UnitSphere₃}
    (hw : ω.val 0 = 0) (hp : ⟪ω.val,spinRay u⟫_ℝ = 0)
variable {c : FinitePart}
variable (X : WilsonIdentity R O c s l)

def WilsonTable.rayValue (O : WilsonTable E V) (A : AngleModes ρ G E)
    (ω : UnitSphere₃) (s a : V) (t : ℝ) :=
  O.value a s (1,A.eval ω) t + O.value s a (1,A.eval ω) t

variable (b : SpacelikeTrace C (halfSite ω) s u (O.rayValue A ω s (F.rayCurrent u)))

include d in
def OrderedOPE.trace : SpacelikeTrace C (halfSite ω) s u (fun t =>
    O.slot s t (F.rayCurrent u) + (d.current u).word.localSum (A.eval ω) t) where
  order := b.order
  err := b.err
  decay := b.decay
  reads := by
    simp_rw [d.read_ray]
    exact b.reads

include X p₀ hu d tr H₀ T h hw hp b in
def WilsonIdentity.sheet (D : LeftCasimir P W) :
    AngularSheet (X.chiral d H₀ D) h A.expansion ω (A.column d.vector) r where
  mean := d.mean X.source p₀ hu
  coeff := H₀.reads X.source p₀ hu d X.scalar D
  angular := d.motion X.source p₀ hu tr
  stabilizer := H₀.stabilizer X.source p₀ hu d tr r X.scalar T h hw hp
  trace := d.trace b

omit [FiniteDimensional ℂ E] [Fintype α] in
theorem WilsonTable.ray_sum (ω : UnitSphere₃) (s a : V) (t : ℝ) :
    O.rayValue A ω s a t = ∑ j, O.c j t • O.both s a (1,A.eval ω) j := by
  simp only [rayValue,value,both,smul_add,Finset.sum_add_distrib]

def WilsonTable.spatial (O : WilsonTable E V) (A : AngleModes ρ G E)
    (C : MultipletChart Z F) (s : V) :=
  ∀ ω : UnitSphere₃, ω.val 0 = 0 → ShortGradient C (halfSite ω) s ∧
    ∀ u : WeylPair, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
      Nonempty (SpacelikeTrace C (halfSite ω) s u (O.rayValue A ω s (F.rayCurrent u)))

include p₀ tr T in
theorem WilsonIdentity.spatial (D : LeftCasimir P W) (a : O.spatial A C s) :
    SpacelikeInputs (X.chiral d H₀ D) h A.expansion (A.column d.vector) := by
  intro ω hw
  obtain ⟨j,g⟩ := a ω hw
  refine ⟨j,fun u hu hp => ?_⟩
  obtain ⟨b⟩ := g u hu hp
  exact ⟨X.sheet p₀ hu d tr (B.rest hu) H₀ T h hw hp b D⟩

#print axioms XuGap.WilsonTable.ray_sum
#print axioms XuGap.WilsonIdentity.spatial

end XuGap
