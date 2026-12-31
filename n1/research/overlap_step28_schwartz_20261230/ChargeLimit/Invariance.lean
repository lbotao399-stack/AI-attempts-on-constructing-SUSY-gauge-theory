import ChargeLimit.PhysicalClosure
import ChargeLimit.CompactOperators

/-! A translation-invariance test for vectors in the original domain.
Only the mixed matrix elements of momentum need to vanish. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit

lemma Flow.stationary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (F : Flow D) (u : D) (hu : F.velocity u = 0) (t : ℝ) :
    F.U t u = (u:H) := by
  have hd (s : ℝ) : HasDerivAt (fun x => F.U x u) 0 s := by
    simpa only [hu,map_zero] using F.derivative s u
  exact (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0).trans (F.zero _)

namespace Physical
variable {T : QuantumTheory}

lemma invariant_sum (W : Kinematics T) (x : T.H) (f : Fin 4 → X)
    (h : ∀ i, T.poincare (f i) 1 x = x) (s : Finset (Fin 4)) :
    T.poincare (∑ i ∈ s, f i) 1 x = x := by
  induction s using Finset.induction_on with
  | empty => simp [W.poincare_one]
  | @insert i s hi ih =>
    have he := W.poincare_mul (f i) (∑ j ∈ s, f j) 1 1
    rw [lorentz_one,one_mulVec,one_mul] at he
    rw [Finset.sum_insert hi,he]
    exact (congrArg (T.poincare (f i) 1) ih).trans (h i)

lemma vacuum_of_momentum_zero (W : IsWightman T) (x : T.domain)
    (h : ∀ μ, T.momentum μ x = 0) : ∃ z : ℂ, (x:T.H) = z • T.vacuum := by
  apply W.vacuum_unique
  intro a
  have ha : a = ∑ i, a i • EuclideanSpace.single i (1:ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hf (i : Fin 4) :
      T.poincare (a i • EuclideanSpace.single i 1) 1 x = (x:T.H) := by
    apply (translationFlow (base W) i).stationary x
    have hi : -Complex.I • (translationFlow (base W) i).velocity x = 0 := h i
    exact (smul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  exact (congrArg (fun b => T.poincare b 1 x) ha).trans
    (invariant_sum (kin W) x _ hf Finset.univ)

theorem vacuum_of_mixed_zero (W : IsWightman T) (x : T.domain)
    (h : ∀ (α β : Fin 2) u, momentumForm T (mixedWeight α β) u x = 0) :
    ∃ z : ℂ, (x:T.H) = z • T.vacuum := by
  apply vacuum_of_momentum_zero W
  intro μ
  apply (domain_dense (base W)).eq_of_inner_right ℂ
  intro u hu
  let b : T.domain := ⟨u,hu⟩
  have he := CompactVectors.extract_component μ (fun ν => ⟪u,T.momentum ν x⟫_ℂ)
    (fun _ _ => 0) (fun α β => (h α β b).symm.trans (momentumForm_mixed (base W) α β b x))
  simpa only [inner_zero_right,mul_zero,Finset.sum_const_zero] using he.symm

end Physical
end ChargeLimit
