import ActualWardIPauliInvariantTrace432
import ActualOrdinaryClassicalChildRecord432
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix

def actualWardIPauliVector432 (v:Fin 3→ℂ):Matrix (Fin 2) (Fin 2) ℂ:=
  ∑ a:Fin 3,v a • actualWardIPauli432 a

/-- Ordered scalar epsilon contraction uses the same actual
matrix trace, with literal finite color coordinates. -/
theorem actualWardColorTraceThreeExpand432
    (u v w:Fin 3→ℂ):
    (1/2:ℂ)*Matrix.trace
      (actualWardIPauliVector432 u*actualWardIPauliVector432 v*
        actualWardIPauliVector432 w)=
      ∑ a:Fin 3,∑ b:Fin 3,∑ c:Fin 3,
        u a*v b*w c*actualWardColorEpsilon432 a b c:=by
  simp only [actualWardIPauliVector432]
  simp_rw [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [←actualWardIPauliTraceThree432]
  ring

/-- Ordered two-vector delta contraction, same true trace. -/
theorem actualWardColorTraceTwoExpand432
    (u v:Fin 3→ℂ):
    -(1/2:ℂ)*Matrix.trace
      (actualWardIPauliVector432 u*actualWardIPauliVector432 v)=
      ∑ a:Fin 3,∑ b:Fin 3,u a*v b*(if a=b then 1 else 0):=by
  simp only [actualWardIPauliVector432]
  simp_rw [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [←actualWardIPauliTraceTwo432]
  ring

/-- Exact numbering of the 27 ordered C3 color choices, no
deduplication when some color components agree. -/
def actualWardC3ColorEquiv432 : (Fin 3→Fin 3) ≃ (Fin 3×Fin 3×Fin 3) where
  toFun c:=(c 0,c 1,c 2)
  invFun p:=![p.1,p.2.1,p.2.2]
  left_inv c:=by funext i; fin_cases i <;> rfl
  right_inv p:=rfl

theorem actualWardC3ColorSum432 (f:Fin 3→Fin 3→Fin 3→ℂ):
    (∑ c:Fin 3→Fin 3,f (c 0) (c 1) (c 2))=
      ∑ a:Fin 3,∑ b:Fin 3,∑ c:Fin 3,f a b c:=by
  calc
    _=∑ p:Fin 3×Fin 3×Fin 3,f p.1 p.2.1 p.2.2:=
      Fintype.sum_equiv actualWardC3ColorEquiv432 _ _ (fun c=>rfl)
    _=_:=by simp [Fintype.sum_prod_type]

/-- Exact actual new C3 invariant tensor represented by the
literal two-by-two trace. The real color tensor in the child
record agrees with the actual complex trace epsilon. -/
theorem actualWardC3TensorTrace432 (v:Fin 3→Fin 3→ℂ):
    (∑ c:Fin 3→Fin 3,(actualClassicalEpsilon432 c:ℂ)*
      ∏ j:Fin 3,v j (c j))=
      (1/2:ℂ)*Matrix.trace
        (actualWardIPauliVector432 (v 0)*actualWardIPauliVector432 (v 1)*
          actualWardIPauliVector432 (v 2)):=by
  rw [actualWardColorTraceThreeExpand432]
  calc
    _=∑ c:Fin 3→Fin 3,
        v 0 (c 0)*v 1 (c 1)*v 2 (c 2)*
          actualWardColorEpsilon432 (c 0) (c 1) (c 2):=by
      apply Finset.sum_congr rfl
      intro c _
      rw [Fin.prod_univ_three]
      unfold actualClassicalEpsilon432 actualWardColorEpsilon432
      split <;> try split <;> simp <;> ring
    _=_:=actualWardC3ColorSum432 _

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualWardColorTraceThreeExpand432
#print axioms Step17Source.Occupied.Marked.actualWardColorTraceTwoExpand432
#print axioms Step17Source.Occupied.Marked.actualWardC3TensorTrace432
