import XuGap.UnitWilson

/-!
# The fixed local terms in the inward expansion

The two point primitives are chosen before reading any energy band.
Only the unintegrated local coefficient sums on the spatial ray are
matched to the Euclidean expansion.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap


variable {V : Type} [AddCommGroup V] [Module ℂ V] {u : WeylPair}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω A B I T W ι' : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
    {R : RotationFields V} {A' : RotationTests T} {φ : T →ₗ[ℂ] V →ₗ[ℂ] W}
    {K : UnitGradient D S P E} {fp : FinitePart}
    {g : DottedFrame S (conj u) R.q} {L : PointBoost R.q} {shell : RotationShell R A' φ ι'}
    (a₀ : CollisionDescent K fp g u L shell)
    (G : AngularMotion D K.N (conj u) (R.along u) R.q)

def CollisionDescent.pointSum : V := a₀.primitive + G.primitive fp K.w

def CollisionDescent.unitEven (M : WilsonWord E) : E :=
  K.i (a₀.pointSum G) + M.integrated fp

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem CollisionDescent.local_terms (U : WilsonWord E)
    (match_ray : ∀ᶠ t in atTop, (∑ k, U.c k t • U.O k) =
      K.i ((∑ i, u i • (a₀.U i).localSum () t) + G.U.localSum (D.ev K.w) t)) :
    U.localPart fp =
      K.i (R.along u (S.fundamental K.v (conj u) + K.angular fp (conj u)) +
        R.q (a₀.pointSum G) + R.along u (g.higher K.v)) := by
  have hg : G.U.part fp (D.ev K.w) =
      R.along u (K.angular fp (conj u)) + R.q (G.primitive fp K.w) :=
    G.displacement fp K.w K.L K.hL
  rw [U.directional fp K.i a₀.U u G.U _ match_ray,a₀.identity,hg,pointSum,
    map_add (R.along u),map_add R.q]
  congr 1
  abel

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem CollisionDescent.fixed_terms
    (hpar : ∀ b k, L.parity (G.M.field b k) = G.M.field b k)
    (hstab : ∀ t, ∃ (T' : Module.End ℂ B) (R' R'' : Module.End ℂ A),
      (∀ b, D.d (T' b) = R' (D.d b)) ∧
      (∀ b, D.d (LinearMap.adjoint T' b) = R'' (D.d b)) ∧ R' (D.ev K.w) = D.ev K.w ∧
      ∀ b k, L.act t (G.M.field b k) = (Real.exp (t*2) : ℂ) • G.M.field (T' b) k) :
    L.parity (a₀.pointSum G) = a₀.pointSum G ∧ L.Weight 2 (a₀.pointSum G) := by
  have hw := G.point_weights fp K.w L hpar hstab
  constructor
  · rw [pointSum,map_add,a₀.weights.1,hw.1]
  · intro t
    rw [pointSum,map_add,a₀.weights.2 t,hw.2 t,smul_add]

#print axioms XuGap.CollisionDescent.local_terms
#print axioms XuGap.CollisionDescent.fixed_terms

end XuGap
