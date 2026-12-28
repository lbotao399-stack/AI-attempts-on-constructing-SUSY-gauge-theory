import XuGap.ChartParity

/-!
# From compact-test parity to actual local field polynomials

The approximation cost is allowed to depend on the chosen component.
Its energy degree is bounded independently of the units. An arbitrary
scalar normalization at each energy scale does not affect this degree.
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

variable {C} {p : Bool} {v w : V}

variable {r : ℝ} (a : C.HasParity p v)

def MultipletChart.degree (C : MultipletChart Z F) (p : Bool) (v : V) :=
  fieldDegree (Z.fields.form (C.label p v))

include a in
theorem MultipletChart.HasParity.approx (hr : 0 < r) :
    ∃ d : FieldApprox Z e r p (C.scaledPoint e v), d.k ≤ C.degree p v := by
  by_cases h : Z.fields.parity (C.label p v) = p
  · let i := C.label p v
    have hp : ∃ d : FieldApprox Z e r (Z.fields.parity i) (Z.pointSlice i e),
        d.k ≤ C.degree p v := ⟨Z.pointApprox i e hr,le_rfl⟩
    have he : Z.pointSlice i e = C.scaledPoint e v := funext fun _ => (C.single a.1 _).symm
    rw [he,show Z.fields.parity i = p from h] at hp
    exact hp
  have h0 : C.scaledPoint e v = 0 := by
    funext c
    rw [MultipletChart.scaledPoint,a.unmatched h]
    rfl
  rw [h0]
  exact ⟨FieldApprox.zero Z e r p,Nat.zero_le _⟩

include a in
theorem MultipletChart.HasParity.regular (hr : 0 < r) (z : ℂ) {m : ℕ} {K : ℝ}
    (g : SliceGrowth (z • C.scaledPoint e v) m K) :
    Nonempty (RegularSlice Z e r p (z • C.scaledPoint e v) (max m (C.degree p v+1)) (K+1)) := by
  obtain ⟨d,h⟩ := a.approx e hr
  have hc : CoherentSlice J e (z • C.scaledPoint e v) := by
    intro c b hs hb
    have ht := C.coherent v e hs hb
    rw [Pi.smul_apply,Pi.smul_apply,compressed,mul_smul_comm,smul_mul_assoc]
    exact congrArg (fun X => z • X) ht
  exact ⟨((d.scale z).regular hc g).promote
    (max_le_max le_rfl (Nat.succ_le_succ h)) le_rfl⟩

#print axioms XuGap.MultipletChart.HasParity.approx
#print axioms XuGap.MultipletChart.HasParity.regular

end XuGap
