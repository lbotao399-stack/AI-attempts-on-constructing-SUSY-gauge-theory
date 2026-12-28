import XuGap.RadialTable

/-!
# The three spacelike estimates in the same chart

Each estimate is an inequality on actual compressed fields and
the local part at that same direction. Radii are measured through
inward logarithmic time. Orders may depend on the ray and word.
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
variable {ω : UnitSphere₃} {p : ℂ × E}
variable {A O Y} (hw : ω.val 0 = 0) (hp : ⟪ω.val,spinRay u⟫_ℝ = 0) (T : CapLift Z.action)

def MultipletChart.logCurrent (C : MultipletChart Z F) (x : Spatial) (s a : V)
    (c t : ℝ) := C.lineW x s a (Real.exp t) c

structure SurfaceRemainders (Y : SpecialTensor R) (A : AngleModes ρ G E) (O : WilsonTable E V)
    (s : V) : Prop where
  local_c : O.integrable
  gradient : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ i : Fin 2,
    let v := F.oneForm (spaceVector (halfSite ω)) (spinUnit i)
    CutRemainder C (C.logN (halfSite ω) s v) (O.gradientAt A ω s v)
  current : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    CutRemainder C (C.logCurrent (halfSite ω) s (F.rayCurrent u))
      (O.rayValue A ω s (F.rayCurrent u))
  curl : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    CutRemainder C (Y.logPrimitive u (halfSite ω) s)
      (O.curlAt A ω s (F.rayCurrent u) (F.oneForm (spaceVector (halfSite ω)) (conj u))
        (Y.primitive u (halfSite ω)))

omit [MeasurableSpace Λ] in
theorem MultipletChart.annular_current (C : MultipletChart Z F) (hx : x ≠ 0)
    (hs : SingleParity F false s) (u : WeylPair) :
    AnnularCuts J (C.logCurrent x s (F.rayCurrent u)) :=
  (C.annular_pair (F.current_odd u) hs hx).plus (C.annular_pair hs (F.current_odd u) hx)

#print axioms XuGap.MultipletChart.annular_current

end XuGap
