import XuGap.PrimitiveWeight

/-!
# From point covariance to the four component laws in a common frame
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u v : WeylPair} {s one : V} {x y : Spatial} {T : SpinFrame Z u v}

def SpinFrame.aligned (T : SpinFrame Z u v) (B : SpinKinematics Z.action) : Prop :=
  ∀ E : GapScale, B.matrix (T.boost E).g u = (boostFactor E (1/2))⁻¹ • v ∧
    B.matrix (T.boost E).g (spinPartner u) = boostFactor E (1/2) • spinPartner v

include A in
theorem SpinMultiplet.weight {j : ℝ} {f w : V}
    (h : ∀ E : GapScale, A.act (T.boost E).g f = (boostFactor E j)⁻¹ • w) :
    T.component C j f w := by
  intro E i l
  have k := A.point (T.boost E).g f i l
  rw [h,C.point_scale] at k
  rw [k,mul_inv_cancel_left₀ (boostFactor_ne _ _)]

include A in
theorem SpinMultiplet.scalar_weight (k : ScalarIdentity F one) (hn : C.normalizedUnit one)
    (a : ∀ g, A.act g s = s) (z : ℂ) :
    T.component C 0 (s-z • one) (s-z • one) := by
  have e (i l : J.resolution.smooth) :
      C.point (s-z • one) i l = C.point s i l - z * ⟪i,l⟫_ℂ := by
    rw [sub_eq_add_neg,← neg_smul,C.point_add,C.point_scale,C.unit_entry k hn,neg_mul,sub_eq_add_neg]
  intro E i l
  have h := A.point (T.boost E).g s i l
  rw [a] at h
  rw [e,e,Z.action.transform_inner,h]
  simp [boostFactor]

variable (b : T.aligned B) (p : T.separation x y)

include A b in
theorem SpinMultiplet.current_weight :
    T.component C (3/2) (F.rayCurrent u) (F.rayCurrent v) := by
  apply A.weight
  intro E
  have e : (boostFactor E (1/2))^3 = boostFactor E (3/2) := by
    rw [pow_succ,pow_two,← boostFactor_add,← boostFactor_add]
    norm_num
  rw [A.current,(b E).1,← e,← inv_pow]
  simp only [boostFactor,← Complex.ofReal_inv,F.current_scale]

include A b p in
theorem SpinMultiplet.velocity_weight :
    T.component C (1/2) (F.oneForm (spaceVector x) (conj u)) (F.oneForm (spaceVector y) (conj v)) := by
  apply A.weight
  intro E
  rw [A.velocity,(b E).1,p E]
  simp only [boostFactor,← Complex.ofReal_inv,conj_real_smul,map_smul]

include A b p in
theorem SpinMultiplet.primitive_weight :
    T.component C 2
      (F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (R (dottedQuartic u)))
      (F.movingPrimitive (spaceVector y) v (spinPartner (conj v)) (R (dottedQuartic v))) := by
  apply A.weight
  intro E
  let c := (Real.exp (Real.log (1/(E:ℝ)) * (1/2)))⁻¹
  have e : (c:ℂ) = (boostFactor E (1/2))⁻¹ := Complex.ofReal_inv _
  have l : B.matrix (T.boost E).g u = (c:ℂ) • v := by rw [e,(b E).1]
  have r : B.matrix (T.boost E).g (spinPartner u) = (c:ℂ)⁻¹ • spinPartner v := by
    rw [e,inv_inv,(b E).2]
  rw [A.primitive l r (by unfold c; positivity),p E,e,inv_pow,boostFactor_four]

#print axioms XuGap.SpinMultiplet.weight
#print axioms XuGap.SpinMultiplet.scalar_weight
#print axioms XuGap.SpinMultiplet.current_weight
#print axioms XuGap.SpinMultiplet.velocity_weight
#print axioms XuGap.SpinMultiplet.primitive_weight

end XuGap
