import Mathlib

/-! The actual full truncated projected reading map need not commute
with diagonal quarter phases. It suffices that its kernel is invariant.
This is precisely original charge-equivariance Lemma2(b), not
individual projected reading equivariance. No post-fit averaging. -/
noncomputable section
namespace WeightTurn
variable {C R A V:Type*} [AddCommGroup C] [Module ℂ C]
  [AddCommGroup R] [Module ℂ R] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup V] [Module ℂ V]

theorem actualOldFitKernelInvariant432
    (P:A→ₗ[ℂ]R)(D:C→ₗ[ℂ]A)(raw:V→ₗ[ℂ]A)
    (Q:A→ₗ[ℂ]A)(T:C→ₗ[ℂ]C)(t:V→ₗ[ℂ]V)
    (hKernel:∀a,P a=0→P (Q a)=0)
    (hD:∀c,D (T c)=Q (D c))
    (hRaw:∀v,raw (t v)=Q (raw v))
    (e:V→ₗ[ℂ]C)(hFit:∀v,P (D (e v))=P (raw v))
    (hInjective:Function.Injective (P.comp D))(v:V):
    T (e v)=e (t v):=by
  apply hInjective
  change P (D (T (e v)))=P (D (e (t v)))
  have hz:P (D (e v)-raw v)=0:=by rw [map_sub,hFit,sub_self]
  have hz' := hKernel _ hz
  rw [map_sub,map_sub,←hD,←hRaw,sub_eq_zero] at hz'
  rw [hFit]
  exact hz'

/-- Original lower-column correction is the unique point in the
actual lower span whose residual has zero complete lower readings.
Invariance of the residual kernel proves it without any commutation
claim for a single P_w. -/
theorem actualOldLowerColumnProjection432
    (P:A→ₗ[ℂ]R)(D:C→ₗ[ℂ]A)(Q:A→ₗ[ℂ]A)(T:C→ₗ[ℂ]C)
    (hKernel:∀a,P a=0→P (Q a)=0)
    (hD:∀c,D (T c)=Q (D c))
    (E:A→ₗ[ℂ]C)(hE:∀a,P (D (E a))=P a)
    (hInjective:Function.Injective (P.comp D))(a:A):
    T (E a)=E (Q a):=
  actualOldFitKernelInvariant432 P D (LinearMap.id : A→ₗ[ℂ]A)
    Q T Q hKernel hD (fun _=>rfl) E hE hInjective a

end WeightTurn

#print axioms WeightTurn.actualOldFitKernelInvariant432
#print axioms WeightTurn.actualOldLowerColumnProjection432
