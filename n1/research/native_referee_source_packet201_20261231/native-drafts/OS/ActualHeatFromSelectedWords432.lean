import ActualSelectedReconstruct432
import Mathlib.Data.Real.NNReal

/-! Actual selected word translation is a contraction before
analytic reconstruction. Use the same finite reflection Gram,
exact time-shift semigroup and original bounded long-time pairs;
no pre-existing bounded heat operator is assumed. -/
namespace TargetReconstruction.Reconstruction.ActualSelected
open Paper Complex Filter
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Actual one-time shift descends by its exact reflected Gram
symmetry, on the algebraic admitted word core. -/
theorem actualShiftDescends
    (G : Points V) (vec : Word V→H) (shift refl : Word V→Word V)
    (ok : Word V→Prop)
    (hshift : ∀ w,ok w→ok (shift w))
    (hGram : ∀ u w,ok u→ok w→⟪vec u,vec w⟫_ℂ=value G (refl u++w))
    (sym : ∀ u w,ok u→ok w→value G (refl (shift u)++w) =
      value G (refl u++shift w))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : {w : Word V // ok w}=>vec w.val))) :
    ∃ A : H→ₗ[ℂ] H, (∀ w,ok w→A (vec w)=vec (shift w)) ∧
      ∀ x y,⟪A x,y⟫_ℂ=⟪x,A y⟫_ℂ := by
  classical
  let I := {w : Word V//ok w}
  let read : (I→₀ℂ)→ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun w=>vec w.val)
  let L : (I→₀ℂ)→ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun w=>vec (shift w.val))
  have hp (x y : I→₀ℂ) : ⟪L x,read y⟫_ℂ=⟪read x,L y⟫_ℂ := by
    simp only [L,read,Finsupp.linearCombination_apply,Finsupp.sum,
      sum_inner,inner_sum,inner_smul_left,inner_smul_right]
    refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun w _=>?_
    rw [hGram _ _ (hshift _ u.2) w.2,hGram _ _ u.2 (hshift _ w.2),
      sym _ _ u.2 w.2]
  obtain ⟨A,B,hA,hB,hab⟩ := actualAdjointDescends read L L span hp
  have he : A=B := by
    ext x
    obtain ⟨a,rfl⟩ := span x
    change A (read a)=B (read a)
    rw [hA,hB]
  refine ⟨A,?_,?_⟩
  · intro w hw
    simpa only [read,L,Finsupp.linearCombination_single,one_smul] using
      hA (Finsupp.single (⟨w,hw⟩:I) 1)
  · simpa only [←he] using hab

/-- Exact time-translation semigroup on the same admitted core.
The only geometric operands are the literal earlier word shifts,
their additive law and actual reflected pair symmetry. -/
theorem actualShiftSemigroup
    (G : Points V) (vec : Word V→H) (shift : ℝ≥0→Word V→Word V)
    (refl : Word V→Word V) (ok : Word V→Prop)
    (hshift : ∀ t w,ok w→ok (shift t w))
    (shift0 : ∀ w,shift 0 w=w)
    (shiftAdd : ∀ s t w,shift (s+t) w=shift s (shift t w))
    (hGram : ∀ u w,ok u→ok w→⟪vec u,vec w⟫_ℂ=value G (refl u++w))
    (sym : ∀ t u w,ok u→ok w→value G (refl (shift t u)++w) =
      value G (refl u++shift t w))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : {w : Word V // ok w}=>vec w.val))) :
    ∃ T : ℝ≥0→H→ₗ[ℂ] H,
      (∀ t w,ok w→T t (vec w)=vec (shift t w)) ∧
      (∀ t x y,⟪T t x,y⟫_ℂ=⟪x,T t y⟫_ℂ) ∧
      T 0=1 ∧ ∀ s t,T (s+t)=T s*T t := by
  classical
  choose T hT hs using fun t=>actualShiftDescends G vec (shift t) refl ok
    (hshift t) hGram (sym t) span
  have extWord (A B : H→ₗ[ℂ] H)
      (he : ∀ w,ok w→A (vec w)=B (vec w)) : A=B := by
    ext x
    obtain ⟨r,rfl⟩ := span x
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    exact Finset.sum_congr rfl fun w _=>congrArg (fun y=>r w•y) (he w.val w.2)
  refine ⟨T,hT,hs,?_,?_⟩
  · apply extWord
    intro w hw
    rw [hT _ _ hw,shift0]
    rfl
  · intro s t
    apply extWord
    intro w hw
    rw [hT _ _ hw,shiftAdd,LinearMap.mul_apply,hT _ _ hw,
      hT _ _ (hshift _ _ hw)]

/-- Long-time diagonal bound on every finite vector, paid by
the actual long-time reflected pair estimate, not a uniform
bound on all word lengths. -/
theorem actualShiftLongBoundFromWordPairs
    (G : Points V) (vec : Word V→H) (shift : ℝ≥0→Word V→Word V)
    (refl : Word V→Word V) (ok : Word V→Prop) (T : ℝ≥0→H→ₗ[ℂ] H)
    (hshift : ∀ t w,ok w→ok (shift t w))
    (hT : ∀ t w,ok w→T t (vec w)=vec (shift t w))
    (hGram : ∀ u w,ok u→ok w→⟪vec u,vec w⟫_ℂ=value G (refl u++w))
    (span : ∀ ψ : H,∃ (m : ℕ) (c : Fin m→ℂ) (w : Fin m→Word V),
      (∀ i,ok (w i)) ∧ ψ=∑ i,c i•vec (w i))
    (source : ∀ u w,ok u→ok w→∃ C : ℝ,∀ t : ℝ≥0,
      ‖value G (refl u++shift t w)‖≤C) :
    ∀ ψ,∃ C : ℝ,∀ t : ℝ≥0,‖⟪ψ,T t ψ⟫_ℂ‖≤C := by
  intro ψ
  obtain ⟨m,c,w,hw,rfl⟩ := span ψ
  choose C hC using fun i j : Fin m=>source (w i) (w j) (hw i) (hw j)
  refine ⟨∑ i,∑ j,‖c i‖*‖c j‖*C i j,?_⟩
  intro t
  have he : ⟪∑ i,c i•vec (w i),T t (∑ j,c j•vec (w j))⟫_ℂ =
      ∑ i,∑ j,conj (c i)*c j*value G (refl (w i)++shift t (w j)) := by
    simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    rw [hT _ _ (hw j),hGram _ _ (hw i) (hshift _ _ (hw j))]
    ring
  rw [he]
  calc
    _ ≤ ∑ i,∑ j,‖conj (c i)*c j*value G (refl (w i)++shift t (w j))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>norm_sum_le _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hC i j t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Boundedness of long translations in the actual selected
finite word read gives contraction of every descended shift:
positive symmetric semigroup, dyadic powers and D=1. No
self-adjoint H/energy spectrum assumed for this step. -/
theorem actualShiftContraction
    (T : ℝ≥0→H→ₗ[ℂ] H)
    (hT0 : T 0=1) (hAdd : ∀ s t,T (s+t)=T s*T t)
    (hs : ∀ t x y,⟪T t x,y⟫_ℂ=⟪x,T t y⟫_ℂ)
    (longBound : ∀ ψ,∃ C : ℝ,∀ t : ℝ≥0,‖⟪ψ,T t ψ⟫_ℂ‖≤C) :
    ∀ t ψ,‖T t ψ‖≤‖ψ‖ := by
  intro t
  have hpow (s : ℝ≥0) (n : ℕ) : (T s)^n=T (n•s) := by
    induction n with
    | zero => simp [hT0]
    | succ n ih => rw [pow_succ,ih,add_nsmul,one_nsmul,hAdd]
  have hnorm := ActualSlab.actualSlabCoreNorm (T t) (T t) (hs t)
    1 zero_lt_one (by
      intro ψ hψ
      obtain ⟨C,hC⟩ := longBound ψ
      refine ⟨C,Eventually.of_forall fun i=>?_⟩
      rw [ActualSlab.slabB,←hAdd,hpow]
      simpa using (Complex.re_le_norm _).trans (hC ((2^i:ℕ)•(t+t))))
  simpa using hnorm

end
end TargetReconstruction.Reconstruction.ActualSelected
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualShiftDescends
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualShiftSemigroup
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualShiftContraction
#print axioms TargetReconstruction.Reconstruction.ActualSelected.actualShiftLongBoundFromWordPairs
