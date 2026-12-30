import XuGap.SharpLowGraph
import XuGap.SharpLowTransfer

/-!
# Borel change of the finite operators, including the clamped solve
-/

noncomputable section
open LinearMap Set
namespace XuGap.SharpLow

variable {Ω E Y Z : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]

def Borel (A : Ω → E →ₗ[ℂ] Y) : Prop :=
  Measurable fun ω => (A ω).toContinuousLinearMap

omit [FiniteDimensional ℂ Z] in
theorem Borel.comp {A : Ω → Y →ₗ[ℂ] Z} {B : Ω → E →ₗ[ℂ] Y}
    (ha : Borel A) (hb : Borel B) : Borel (fun ω => (A ω).comp (B ω)) := by
  haveI := operator_proper E Y
  unfold Borel at *
  have h : Continuous (fun p : (Y →L[ℂ] Z) × (E →L[ℂ] Y) => p.1.comp p.2) := by fun_prop
  exact h.measurable.comp (ha.prodMk hb)

theorem Borel.adj {B : Ω → E →ₗ[ℂ] Y} (hb : Borel B) :
    Borel (fun ω => adjoint (B ω)) := by
  unfold Borel at *
  haveI := FiniteDimensional.complete ℂ E
  haveI := FiniteDimensional.complete ℂ Y
  simp only [LinearMap.adjoint_toContinuousLinearMap]
  exact ContinuousLinearMap.adjoint.continuous.measurable.comp hb

variable {P F : Ω → E →ₗ[ℂ] E} {c : ℝ} (hc : 0 < c) (hc' : c < 1)

theorem Borel.rest (hp : Borel P) : Borel (fun ω => hidden (P ω)) := by
  haveI := operator_proper E E
  have h : Continuous (fun A : E →L[ℂ] E => ContinuousLinearMap.id ℂ E - A) := by fun_prop
  exact h.measurable.comp hp

include hc in
theorem Borel.bound (hp : Borel P) : Borel (fun ω => clamp c (P ω)) := by
  haveI := operator_proper E E
  have h : Continuous (fun A : E →L[ℂ] E => ((c / max c ‖A‖ : ℝ) : ℂ) • A) := by
    have h0 : ∀ A : E →L[ℂ] E, max c ‖A‖ ≠ 0 :=
      fun A => (hc.trans_le (le_max_left _ _)).ne'
    fun_prop (disch := assumption)
  exact h.measurable.comp hp

theorem Borel.recover (hp : Borel P) (hf : Borel F) :
    Borel (fun ω => SharpLow.recover hc hc' (P ω) (F ω)) := by
  haveI := operator_proper E E
  let D := E →L[ℂ] E
  let W := fun ω => correction (P ω) (F ω)
  have hw : Borel W := hp.rest.comp hf
  have h1 := hw.bound hc
  unfold Borel at h1 hp ⊢
  let J := fun (p : D × D) (A : D) (_ : ℝ) => ∀ x : E, A x - p.1 (A x) = p.2 x
  have hclosed : IsClosed {p : (D × D) × D × ℝ | J p.1 p.2.1 p.2.2} := by
    unfold J D
    simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
  refine graph_read (h1.prodMk hp) J hclosed ?_
  intro ω A
  constructor
  · rintro ⟨_,ha⟩
    apply ContinuousLinearMap.ext
    intro x
    exact (recover_iff hc hc' (P ω) (F ω) x (A x)).mpr (ha x)
  · rintro rfl
    exact ⟨0,fun x => recover_equation hc hc' (P ω) (F ω) x⟩

#print axioms XuGap.SharpLow.Borel
#print axioms XuGap.SharpLow.Borel.comp
#print axioms XuGap.SharpLow.Borel.adj
#print axioms XuGap.SharpLow.Borel.rest
#print axioms XuGap.SharpLow.Borel.bound
#print axioms XuGap.SharpLow.Borel.recover

end XuGap.SharpLow
