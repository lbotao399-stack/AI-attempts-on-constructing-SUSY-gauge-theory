import LocalBounds.TimeSites

/-!
# Linear identities of smeared fields restrict to each time line

On the smooth domain, every pair of vectors has the same continuous
matrix kernel for compact spacetime tests and for time tests. This
property survives linear combinations and multiplication on either
side by any fixed domain operator with a domain adjoint. It is not
asserted for two fields smeared with the same variable test.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
local notation "OpH" => H →L[ℂ] H
variable {A C : t.compact → Ops D} {B E : Spacetime → TimeTest → Ops D}

def Compose.lineLift (t : Tests S) (A : t.compact → Ops D) (B : Spacetime → TimeTest → Ops D) : Prop :=
  ∀ u v : D, ∃ K : Spacetime → ℂ, Continuous K ∧
    (∀ h : t.compact, Integrable (fun z => (t.val h z : ℂ) * K z) ∧
      ⟪u,(A h).act v⟫_ℂ = ∫ z, (t.val h z : ℂ) * K z) ∧
    ∀ x (f : TimeTest), Integrable (fun r => f r * K (x+r • basis 0)) ∧
      ⟪u,(B x f).act v⟫_ℂ = ∫ r, f r * K (x+r • basis 0)

theorem Compose.lift_point (t : Tests S) (F : PointFamily m Λ) (a : Λ) :
    lineLift t (F.read g pos t a) (fun x f => lineOperator g pos (F.point a) f x) := by
  intro u v
  refine ⟨_,(F.point a).regular_continuous m u v,?_,?_⟩
  · intro h
    exact ⟨Chart.spacetime.weak_integrable m (F.point a) (t.schwartz h) u v,
      Chart.spacetime.weak g pos (F.point a) (t.schwartz h) u v⟩
  · intro x f
    exact ⟨(Chart.line x).weak_integrable m (F.point a) f u v,
      (Chart.line x).weak g pos (F.point a) f u v⟩

omit [CompleteSpace H] in
theorem Compose.lift_add (h : lineLift t A B) (k : lineLift t C E) :
    lineLift t (fun a => A a + C a) (fun x f => B x f + E x f) := by
  intro u v
  obtain ⟨K,hK,a,b⟩ := h u v
  obtain ⟨L,hL,c,d⟩ := k u v
  refine ⟨fun z => K z + L z,hK.add hL,?_,?_⟩
  · intro f
    simp_rw [mul_add]
    refine ⟨(a f).1.add (c f).1,?_⟩
    change ⟪u,(A f).act v + (C f).act v⟫_ℂ = _
    rw [inner_add_right,(a f).2,(c f).2,integral_add (a f).1 (c f).1]
  · intro x f
    simp_rw [mul_add]
    refine ⟨(b x f).1.add (d x f).1,?_⟩
    change ⟪u,(B x f).act v + (E x f).act v⟫_ℂ = _
    rw [inner_add_right,(b x f).2,(d x f).2,integral_add (b x f).1 (d x f).1]

omit [CompleteSpace H] in
theorem Compose.lift_smul (h : lineLift t A B) (c : ℂ) :
    lineLift t (fun a => c • A a) (fun x f => c • B x f) := by
  intro u v
  obtain ⟨K,hK,a,b⟩ := h u v
  refine ⟨fun z => c * K z,continuous_const.mul hK,?_,?_⟩
  · intro f
    simp_rw [mul_left_comm (t.val f _ : ℂ) c]
    refine ⟨(a f).1.const_mul c,?_⟩
    change ⟪u,c • (A f).act v⟫_ℂ = _
    rw [inner_smul_right,(a f).2,integral_const_mul]
  · intro x f
    simp_rw [mul_left_comm (f _) c]
    refine ⟨(b x f).1.const_mul c,?_⟩
    change ⟪u,c • (B x f).act v⟫_ℂ = _
    rw [inner_smul_right,(b x f).2,integral_const_mul]

omit [CompleteSpace H] in
theorem Compose.lift_sub (h : lineLift t A B) (k : lineLift t C E) :
    lineLift t (fun a => A a - C a) (fun x f => B x f - E x f) := by
  intro u v
  obtain ⟨K,hK,a,b⟩ := h u v
  obtain ⟨L,hL,c,d⟩ := k u v
  refine ⟨fun z => K z - L z,hK.sub hL,?_,?_⟩
  · intro f
    simp_rw [mul_sub]
    refine ⟨(a f).1.sub (c f).1,?_⟩
    change ⟪u,(A f).act v - (C f).act v⟫_ℂ = _
    rw [inner_sub_right,(a f).2,(c f).2,integral_sub (a f).1 (c f).1]
  · intro x f
    simp_rw [mul_sub]
    refine ⟨(b x f).1.sub (d x f).1,?_⟩
    change ⟪u,(B x f).act v - (E x f).act v⟫_ℂ = _
    rw [inner_sub_right,(b x f).2,(d x f).2,integral_sub (b x f).1 (d x f).1]

omit [CompleteSpace H] in
theorem Compose.lift_left (h : lineLift t A B) (T : Ops D) :
    lineLift t (fun a => T * A a) (fun x f => T * B x f) := by
  intro u v
  obtain ⟨K,hK,a,b⟩ := h (T.dagger.act u) v
  have adj (w : D) : ⟪u,T.act w⟫_ℂ = ⟪T.dagger.act u,w⟫_ℂ := by
    rw [← inner_conj_symm,T.pair,inner_conj_symm]
  exact ⟨K,hK,fun f => ⟨(a f).1,(adj _).trans (a f).2⟩,
    fun x f => ⟨(b x f).1,(adj _).trans (b x f).2⟩⟩

omit [CompleteSpace H] in
theorem Compose.lift_right (h : lineLift t A B) (T : Ops D) :
    lineLift t (fun a => A a * T) (fun x f => B x f * T) :=
  fun u v => h u (T.act v)

omit [CompleteSpace H] in
theorem Compose.lift_graded (h : lineLift t A B) (T : Ops D) (p : Bool) :
    lineLift t (fun a => gradedAction T p (A a)) (fun x f => gradedAction T p (B x f)) := by
  cases p
  · exact lift_sub (lift_left h T) (lift_right h T)
  · exact lift_add (lift_left h T) (lift_right h T)

omit [CompleteSpace H] in
theorem Compose.lift_rotated (h : lineLift t A B) (T : Ops D) (p : Bool) :
    lineLift t (fun a => rotatedAction T p (A a)) (fun x f => rotatedAction T p (B x f)) :=
  lift_smul (lift_graded h T p) descentPhase

omit [CompleteSpace H] in
theorem Compose.lift_translation (h : lineLift t A B) (T : Ops D) :
    lineLift t (fun a => translationAction T (A a)) (fun x f => translationAction T (B x f)) :=
  lift_smul (lift_graded h T false) Complex.I

omit [CompleteSpace H] in
theorem Compose.lift_zero (h : lineLift t A B) (hz : ∀ a, A a = 0) (x : Spacetime)
    (f : TimeTest) : B x f = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  obtain ⟨K,hK,a,b⟩ := h u v
  have zero : ∀ z ∈ (univ : Set Spacetime), K z = 0 := by
    apply compact_detects t isOpen_univ hK
    intro r _
    rw [← (a r).2,hz]
    exact inner_zero_right _
  change ⟪u,(B x f).act v⟫_ℂ = ⟪u,(0:D)⟫_ℂ
  rw [(b x f).2,inner_zero_right]
  simp only [fun z => zero z (mem_univ z),mul_zero,integral_zero]

omit [CompleteSpace H] in
theorem Compose.lift_eq (h : lineLift t A B) (k : lineLift t C E)
    (he : ∀ a, A a = C a) (x : Spacetime) (f : TimeTest) : B x f = E x f :=
  sub_eq_zero.mp (lift_zero (lift_sub h k) (fun a => sub_eq_zero.mpr (he a)) x f)

#print axioms XuGap.Compose.lift_point
#print axioms XuGap.Compose.lift_add
#print axioms XuGap.Compose.lift_smul
#print axioms XuGap.Compose.lift_sub
#print axioms XuGap.Compose.lift_left
#print axioms XuGap.Compose.lift_right
#print axioms XuGap.Compose.lift_graded
#print axioms XuGap.Compose.lift_rotated
#print axioms XuGap.Compose.lift_translation
#print axioms XuGap.Compose.lift_zero
#print axioms XuGap.Compose.lift_eq
end XuGap
