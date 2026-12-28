import XuGap.PhysicalFrame

/-!
# All fields of the aligned segment from the same tensor multiplet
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B}
variable (A : SpecialTensor R)
variable (T : CapLift Z.action) (src : ScalarSource C s l)
  (p₀ : ∀ i j, C.HasParity false (F.J i j)) (r : RestAxes B u)
  (hx : ⟪spaceVector x,spinRay u⟫_ℝ = 0)

def SpecialTensor.primitive (u : WeylPair) (x : Spatial) : V :=
  F.velocityB u (oppositeColumn u) (A.site u) (spaceVector x)

include T src p₀ in
theorem SpecialTensor.line (u : WeylPair) (x : Spatial) :
    LocalLine C s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) (A.primitive u x) := by
  have h := R.vector p₀
  exact ⟨src.scalar,(C.descendant_power T (h.current u)).1,
    (C.descendant_power T (h.velocity _ _)).1,
    (C.curl_power T (h.velocityB (A.spin R.aligned _) _ _ _)).1⟩

include src in
omit [MeasurableSpace Λ] in
theorem ScalarSource.spin_zero (v : WeylPair) (L : SpinFrame Z u v) :
    L.component C 0 s s := by
  intro e i j
  simp only [boostFactor,mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
  exact (src.invariant _ i j).symm

def RestAxes.site (r : RestAxes B u) (x : Spatial) := spatialPart (r.isom (spaceVector x))

include hx in
theorem RestAxes.velocity_component :
    (r.frame R).component C (1/2) (F.oneForm (spaceVector x) (conj u))
      (F.oneForm (spaceVector (r.site x)) (conj (spinUnit 0))) := by
  intro e
  apply R.turn
  rw [RestAxes.site,← r.segment hx e]
  exact R.velocity (r.left e) _

include hx in
theorem SpecialTensor.covariant :
    (r.frame R).component C 2 (A.primitive u x) (A.primitive (spinUnit 0) (r.site x)) := by
  intro e
  apply R.turn
  rw [SpecialTensor.primitive,SpecialTensor.primitive,RestAxes.site,← r.segment hx e]
  exact R.moving (r.left e) (r.right e) (A.moving (r.left e)) _

#print axioms XuGap.SpecialTensor.line
#print axioms XuGap.ScalarSource.spin_zero
#print axioms XuGap.RestAxes.velocity_component
#print axioms XuGap.SpecialTensor.covariant

end XuGap
