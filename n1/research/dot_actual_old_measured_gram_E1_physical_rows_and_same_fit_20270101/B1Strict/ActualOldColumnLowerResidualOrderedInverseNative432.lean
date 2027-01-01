import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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


/-! The exact lower-column subtraction and ordered transport of
Columns (4),(6),(7), Charge-equivariance Lemma 4.
Only the complete lower-reading kernel and its zero-residual
top reading are used. Individual projected readings can mix
chiralities at nonzero derivative order. -/
noncomputable section
open scoped BigOperators
namespace WeightTurn
variable {A C V R:Type*}[AddCommGroup A][Module ℂ A]
  [AddCommGroup C][Module ℂ C][AddCommGroup V][Module ℂ V]
  [AddCommGroup R][Module ℂ R]

theorem actualOldLowerCoefficientQuarter432
    (P:A→ₗ[ℂ]R)(D:C→ₗ[ℂ]A)(Q:A→ₗ[ℂ]A)
    (T:C→ₗ[ℂ]C)(t:V→ₗ[ℂ]V)(B:V→ₗ[ℂ]A)
    (hKernel:∀a,P a=0→P (Q a)=0)
    (hD:∀x,D (T x)=Q (D x))(hB:∀v,B (t v)=Q (B v))
    (e:V→ₗ[ℂ]C)(hE:∀v,P (D (e v))=P (B v))
    (hInjective:Function.Injective (P.comp D))(v:V):
    e (t v)=T (e v):=
  (actualOldFitKernelInvariant432 P D B Q T t hKernel hD hB e hE hInjective v).symm

/-- The original residual (1-E)B, before its full top reading.
E is exactly the uniquely solved lower-column coordinate e
followed by its original lower-column lift D. -/
theorem actualOldLowerResidualQuarter432
    (D:C→ₗ[ℂ]A)(Q:A→ₗ[ℂ]A)(T:C→ₗ[ℂ]C)(t:V→ₗ[ℂ]V)
    (B:V→ₗ[ℂ]A)(e:V→ₗ[ℂ]C)
    (hB:∀v,B (t v)=Q (B v))(hD:∀x,D (T x)=Q (D x))
    (he:∀v,e (t v)=T (e v))(v:V):
    B (t v)-D (e (t v))=Q (B v-D (e v)):=by
  rw [hB,he,hD,map_sub]

/-- Top reading equivariance is used ONLY for complete
lower-zero residuals. The top matrix is invertible by the
actual diagonal dominance bound, not by a different fit. -/
theorem actualOldActualTopColumnQuarter432
    (B:V→ₗ[ℂ]A)(E:V→ₗ[ℂ]A)(Q:A→ₗ[ℂ]A)(t:V→ₗ[ℂ]V)
    (P:A→ₗ[ℂ]R)(p:A→ₗ[ℂ]V)
    (hZero:∀v,P (B v-E v)=0)
    (hResidual:∀v,B (t v)-E (t v)=Q (B v-E v))
    (hTop:∀a,P a=0→p (Q a)=t (p a))
    (M:V≃ₗ[ℂ]V)(hM:∀v,M v=p (B v-E v))
    (D:V→ₗ[ℂ]A)(hD:∀v,D (M v)=B v-E v):
    (∀v,M (t v)=t (M v))∧(∀v,D (t v)=Q (D v)):=by
  have hm:∀v,M (t v)=t (M v):=by
    intro v
    rw [hM,hM,hResidual,hTop _ (hZero v)]
  refine ⟨hm,?_⟩
  intro v
  obtain ⟨w,rfl⟩:=M.surjective v
  rw [←hm,hD,hD,hResidual]

theorem actualOldColumnInverseQuarter432
    (M:V≃ₗ[ℂ]V)(t:V→ₗ[ℂ]V)(hM:∀x,M (t x)=t (M x))(x:V):
    M.symm (t x)=t (M.symm x):=by
  apply M.injective
  rw [LinearEquiv.apply_symm_apply,hM,LinearEquiv.apply_symm_apply]

/-- Exact ordered inverse product. The list is supplied in
original Columns (7) application order, not sorted or commuted. -/
def actualOldOrderedColumnInverse432 (L:List (V≃ₗ[ℂ]V))(v:V):V:=
  L.foldl (fun x M=>M.symm x) v

theorem actualOldOrderedColumnInverseQuarter432
    (L:List (V≃ₗ[ℂ]V))(t:V→ₗ[ℂ]V)
    (h:∀M∈L,∀x,M (t x)=t (M x))(v:V):
    actualOldOrderedColumnInverse432 L (t v)=
      t (actualOldOrderedColumnInverse432 L v):=by
  induction L generalizing v with
  | nil=>rfl
  | cons M L ih=>
    change actualOldOrderedColumnInverse432 L (M.symm (t v))=
      t (actualOldOrderedColumnInverse432 L (M.symm v))
    rw [actualOldColumnInverseQuarter432 M t (h M (by simp))]
    exact ih (fun N hn=>h N (by simp [hn])) _

theorem actualOldScaledOrderedColumnInverseQuarter432
    (L:List (V≃ₗ[ℂ]V))(c:ℂ)(t:V→ₗ[ℂ]V)
    (h:∀M∈L,∀x,M (t x)=t (M x))(v:V):
    c • actualOldOrderedColumnInverse432 L (t v)=
      t (c • actualOldOrderedColumnInverse432 L v):=by
  rw [actualOldOrderedColumnInverseQuarter432 L t h,map_smul]

end WeightTurn

#print axioms WeightTurn.actualOldLowerCoefficientQuarter432
#print axioms WeightTurn.actualOldLowerResidualQuarter432
#print axioms WeightTurn.actualOldActualTopColumnQuarter432
#print axioms WeightTurn.actualOldColumnInverseQuarter432
#print axioms WeightTurn.actualOldOrderedColumnInverseQuarter432
#print axioms WeightTurn.actualOldScaledOrderedColumnInverseQuarter432
