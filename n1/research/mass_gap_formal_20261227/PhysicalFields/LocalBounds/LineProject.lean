import LocalBounds.LineLift
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# One linear restriction for all tested single-field actions

The graph is single-valued by compact-test separation. Extend the linear
map on its domain algebraically so even a partial list of physical labels
has a common linear seed. Only graph values will be used. The extension
makes no assertion that an arbitrary distribution admits restriction.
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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}




def Compose.restricts (t : Tests S) (A : t.compact → Module.End ℂ D) (B : (Spacetime → TimeTest → Ops D)) : Prop :=
  ∃ U : t.compact → Ops D, (∀ h, (U h).act = A h) ∧ lineLift t U B

variable {A C : t.compact → Module.End ℂ D} {B E : (Spacetime → TimeTest → Ops D)}

theorem Compose.restricts_unique (h : restricts t A B) (k : restricts t A E) : B = E := by
  obtain ⟨U,u,hu⟩ := h
  obtain ⟨W,w,hw⟩ := k
  funext x f
  exact lift_eq hu hw (fun a => Subtype.ext ((u a).trans (w a).symm)) x f

theorem Compose.restricts_add (h : restricts t A B) (k : restricts t C E) :
    restricts t (A + C) (B + E) := by
  obtain ⟨U,u,hu⟩ := h
  obtain ⟨W,w,hw⟩ := k
  refine ⟨U + W,?_,lift_add hu hw⟩
  intro a
  change (U a).act + (W a).act = A a + C a
  rw [u,w]

theorem Compose.restricts_smul (h : restricts t A B) (c : ℂ) :
    restricts t (c • A) (c • B) := by
  obtain ⟨U,u,hu⟩ := h
  refine ⟨c • U,?_,lift_smul hu c⟩
  intro a
  change c • (U a).act = c • A a
  rw [u]

theorem Compose.restricts_zero (t : Tests S) :
    restricts t (0 : t.compact → Module.End ℂ D) (0 : (Spacetime → TimeTest → Ops D)) := by
  refine ⟨0,fun _ => rfl,?_⟩
  intro u v
  refine ⟨fun _ => 0,continuous_const,?_,?_⟩
  · intro a
    change _ ∧ ⟪u,(0:D)⟫_ℂ = _
    simp
  · intro x f
    change _ ∧ ⟪u,(0:D)⟫_ℂ = _
    simp

theorem Compose.line_extension (D : Submodule ℂ H) (t : Tests S) :
    ∃ L : (t.compact → Module.End ℂ D) →ₗ[ℂ] (Spacetime → TimeTest → Ops D), ∀ A B, restricts t A B → L A = B := by
  let W : Submodule ℂ (t.compact → Module.End ℂ D) :=
    { carrier := {A | ∃ B, restricts t A B}
      add_mem' := by
        rintro A C ⟨B,h⟩ ⟨E,k⟩
        exact ⟨B + E,restricts_add h k⟩
      zero_mem' := ⟨0,restricts_zero t⟩
      smul_mem' := by
        rintro c A ⟨B,h⟩
        exact ⟨c • B,restricts_smul h c⟩ }
  have hex : ∀ a : W, ∃ B, restricts t a.val B := fun a => a.property
  choose f hf using hex
  let K : W →ₗ[ℂ] (Spacetime → TimeTest → Ops D) :=
    { toFun := f
      map_add' := fun a b => restricts_unique (hf (a+b)) (restricts_add (hf a) (hf b))
      map_smul' := fun c a => restricts_unique (hf (c • a)) (restricts_smul (hf a) c) }
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (p := W) (V' := Spacetime → TimeTest → Ops D) K
  refine ⟨L,?_⟩
  intro A B h
  let a : W := ⟨A,B,h⟩
  exact (LinearMap.congr_fun hL a).trans (restricts_unique (hf a) h)

def Compose.lineProject (D : Submodule ℂ H) (t : Tests S) :=
  (line_extension D t).choose

theorem Compose.line_project (h : restricts t A B) :
    lineProject D t A = B :=
  (line_extension D t).choose_spec A B h

theorem Compose.line_field [CompleteSpace H] {s : Sector D} {m : Motion s} {Λ : Type*}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (F : PointFamily m Λ) (a : Λ)
    (h : ∀ r : t.compact, (F.read g pos t a r).act = A r) (x : Spacetime) (f : TimeTest) :
    lineProject D t A x f = lineOperator g pos (F.point a) f x :=
  congrFun (congrFun (line_project (B := fun x f => lineOperator g pos (F.point a) f x)
    ⟨_,h,lift_point g pos t F a⟩) x) f

#print axioms XuGap.Compose.restricts_unique
#print axioms XuGap.Compose.restricts_add
#print axioms XuGap.Compose.restricts_smul
#print axioms XuGap.Compose.restricts_zero
#print axioms XuGap.Compose.line_extension
#print axioms XuGap.Compose.line_project
#print axioms XuGap.Compose.line_field
end XuGap
