import XuGap.OriginBar

/-!
# Xu §6, the five components of the exceptional dotted tensor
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

/-- The undotted degree is zero and the dotted degree is four. -/
def dottedQuartic (u : WeylPair) : SpinSlots 1 5 :=
  spinPowers 0 4 u (conj u)

theorem dottedQuartic_scale (c : ℂ) (u : WeylPair) :
    dottedQuartic (c • u) = (conj c)^4 • dottedQuartic u := by
  have e : conj (c • u) = conj c • conj u := by ext k; simp
  funext i
  rw [dottedQuartic,dottedQuartic,Pi.smul_apply,smul_eq_mul,e]
  unfold spinPowers
  rw [spin_scale 0 i.1,spin_scale 4 i.2,pow_zero,one_mul]
  ring

theorem dottedQuartic_line (z : ℂ) :
    dottedQuartic (spinLine z) = extremal 1 5 z := by
  have e : conj (spinLine z) = spinLine (conj z) := by
    ext i
    fin_cases i <;> simp [spinLine]
  rw [dottedQuartic,e]
  exact spin_extremal 0 4 z

theorem boostFactor_four (E : ℝ) : (boostFactor E (1/2))^4 = boostFactor E 2 := by
  rw [show (4:ℕ) = 2+2 by rfl,pow_add,pow_two,← boostFactor_add,← boostFactor_add]
  norm_num

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} {u v : WeylPair} {T : SpinFrame Z u v}

/-- Only a one-point tensor law on smooth vectors is used. -/
def MultipletChart.quarticCovariance (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) (R : SpinSlots 1 5 →ₗ[ℂ] V) : Prop :=
  ∀ g u, C.contravariant g (R (dottedQuartic u)) (R (dottedQuartic (B.matrix g u)))

theorem SpinFrame.quartic (b : C.quarticCovariance B R)
    (d : ∀ E : GapScale, B.matrix (T.boost E).g u = (boostFactor E (1/2))⁻¹ • v) :
    T.component C 2 (R (dottedQuartic u)) (R (dottedQuartic v)) := by
  intro E i l
  have k := b (T.boost E).g u i l
  rw [d,dottedQuartic_scale,map_inv₀,boostFactor_conj,inv_pow,boostFactor_four,map_smul,
    C.point_scale] at k
  rw [k,mul_inv_cancel_left₀ (boostFactor_ne _ _)]

#print axioms XuGap.dottedQuartic_scale
#print axioms XuGap.dottedQuartic_line
#print axioms XuGap.boostFactor_four
#print axioms XuGap.SpinFrame.quartic

end XuGap
