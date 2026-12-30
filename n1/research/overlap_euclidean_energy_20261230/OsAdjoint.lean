import OsEntries
import OsLaws

/-!
# Symmetry on the word domain and positivity by halving time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : (Word R →₀ ℂ) →ₗ[ℂ] H}
variable {U : tangent → H →L[ℂ] H} {P : ℝ≥0 → H →L[ℂ] H}
variable [CompleteSpace H]

theorem adjoint (r : Regular M h) (d : DenseRange q)
    (a : ∀ u v, ⟪q (atom u),q (atom v)⟫_ℂ = kernel R h u v)
    (p : ∀ t w, P t (q (atom w)) = q (atom (later M t w))) (t) : (P t).adjoint = P t := by
  apply on_span d
  intro w
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  have k (u) : ⟪P t (q u),q (atom w)⟫_ℂ = ⟪q u,P t (q (atom w))⟫_ℂ := by
    induction u using generate with
    | zero => rw [map_zero,map_zero,inner_zero_left,inner_zero_left]
    | add u v i j => rw [map_add,map_add,inner_add_left,inner_add_left,i,j]
    | scale c u i => rw [map_smul,map_smul,inner_smul_left,inner_smul_left,i]
    | single v => rw [p,p,a,a,time_pair r]
  exact d.induction_on (p := fun x => ⟪P t x,q (atom w)⟫_ℂ = ⟪x,P t (q (atom w))⟫_ℂ) z
    (isClosed_eq (by fun_prop) (by fun_prop)) k

theorem positive_time (d : DenseRange q)
    (p : ∀ t w, P t (q (atom w)) = q (atom (later M t w)))
    (k : ∀ t, (P t).adjoint = P t) (t) (z : H) :
    (⟪z,P t z⟫_ℂ).im = 0 ∧ 0 ≤ (⟪z,P t z⟫_ℂ).re := by
  let s := t / 2
  have e : s + s = t := by
    apply NNReal.eq
    simp only [s,NNReal.coe_add,NNReal.coe_div,NNReal.coe_ofNat]
    ring
  have j : ⟪z,P t z⟫_ℂ = ⟪P s z,P s z⟫_ℂ := by
    have v : P t = (P s).comp (P s) := (congrArg P e.symm).trans (add_time d p s s)
    rw [v,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_right,k]
  rw [j,inner_self_eq_norm_sq_to_K]
  change ((‖P s z‖ : ℂ)^2).im = 0 ∧ 0 ≤ ((‖P s z‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,sq_nonneg _⟩

#print axioms OsReflection.adjoint
#print axioms OsReflection.positive_time
end OsReflection
