import LocalBounds.SpinAction
import LocalBounds.SpectralLink
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Canonical extension of energy-cut translations

The compatibility of Motion with the full action only fixes compressed
entries. The coordinate derivative on the full Hilbert space is important:
it kills every vector in the kernel of the energy cut. The group law then
forces the identity on that kernel, for both the left and right action.
-/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose
open Continuum (Motion Generators)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Compose.translation_kernel (A : Spacetime → Op H) (zero : A 0 = 1)
    (add : ∀ x y, A (x+y) = A x * A y) (diff : Differentiable ℝ A)
    (v : H) (h : ∀ i : Fin 4, (fderiv ℝ A 0 (Hook.e i)) v = 0) (x : Spacetime) :
    A x v = v := by
  have hx : (fderiv ℝ A 0 x) v = 0 := by
    rw [← spacetime_sum x,map_sum,ContinuousLinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,ContinuousLinearMap.smul_apply,h,smul_zero]
  have lin := (diff 0).hasFDerivAt.hasLineDerivAt x
  unfold HasLineDerivAt at lin
  simp only [zero_add] at lin
  have atZero : HasDerivAt (fun u : ℝ => A (u • x) v) 0 0 := by
    have p := ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 lin
    change HasDerivAt (fun u : ℝ => A (u • x) v) ((fderiv ℝ A 0 x) v) 0 at p
    rwa [hx] at p
  have atPoint (t : ℝ) : HasDerivAt (fun u : ℝ => A (u • x) v) 0 t := by
    have q : HasDerivAt (fun u : ℝ => A (t • x) (A (u • x) v)) 0 (t-t) := by
      rw [sub_self]
      have p := ((A (t • x)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 atZero
      rw [map_zero] at p
      exact p
    have e : (fun u : ℝ => A (t • x) (A ((u-t) • x) v)) = fun u : ℝ => A (u • x) v := by
      funext u
      rw [← ContinuousLinearMap.mul_apply,← add,← add_smul,add_sub_cancel]
    have r := q.comp_sub_const t t
    rwa [e] at r
  have eq := is_const_of_deriv_eq_zero (fun t => (atPoint t).differentiableAt)
    (fun t => (atPoint t).deriv) 1 0
  simpa only [one_smul,zero_smul,zero,ContinuousLinearMap.one_apply] using eq

variable [CompleteSpace H] {D : Submodule ℂ H} {s : Continuum.Sector D}
    {m : Motion s} {d : ℝ}

theorem Compose.cut_kernel (g : Generators m) (hd : 0 < d) (v : H) (hv : s.P d v = 0)
    (x : Spacetime) : (m.tr d).L x v = v ∧ (m.tr d).R x v = v := by
  have hz (i : Fin 4) : s.right hd.le (g.π i) v = 0 := by
    change ((g.π i).act (s.cut.core hd.le v) : H) = 0
    rw [show s.cut.core hd.le v = 0 from Subtype.ext hv,map_zero]
    rfl
  constructor
  · refine translation_kernel _ (m.tr d).l0 (m.tr d).mulL (m.tr d).diffL v ?_ x
    intro i
    have h := (((m.tr d).diffL 0).hasFDerivAt.hasLineDerivAt (Hook.e i)).unique (g.left d hd i)
    rw [h,ContinuousLinearMap.smul_apply,hz,smul_zero]
  · have add (x y : Spacetime) : (m.tr d).R (x+y) = (m.tr d).R x * (m.tr d).R y := by
      rw [add_comm,(m.tr d).mulR]
    refine translation_kernel _ (m.tr d).r0 add (m.tr d).diffR v ?_ x
    intro i
    have h := (((m.tr d).diffR 0).hasFDerivAt.hasLineDerivAt (Hook.e i)).unique (g.right d hd i)
    rw [h,ContinuousLinearMap.smul_apply,hz,smul_zero]

theorem Compose.cut_left (m : Motion s) (hd : 0 < d) (x : Spacetime) (v : H) :
    (m.tr d).L x (s.P d v) = m.U (-x) (s.P d v) := by
  apply ext_inner_left ℂ
  intro w
  rw [← ContinuousLinearMap.adjoint_inner_left,← s.cut.hermitian d hd.le,m.left d hd,
    ← ContinuousLinearMap.adjoint_inner_right,m.unitary,s.cut.hermitian d hd.le,
    ← ContinuousLinearMap.mul_apply,(ambient_reduce m hd.le (-x)).eq,ContinuousLinearMap.mul_apply]

theorem Compose.cut_right (m : Motion s) (hd : 0 < d) (x : Spacetime) (v : H) :
    (m.tr d).R x (s.P d v) = m.U x (s.P d v) := by
  have eq := m.right d hd x (s.P d v)
  rw [s.cut.idem d hd.le] at eq
  have noExcess (y : H) (h : ‖y‖ ≤ ‖s.P d y‖) : y = s.P d y := by
    have hinner := s.cut.hermitian d hd.le y (s.P d y)
    rw [s.cut.idem d hd.le] at hinner
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have n := norm_sub_sq (𝕜 := ℂ) y (s.P d y)
    rw [← hinner,inner_self_eq_norm_sq] at n
    nlinarith [norm_nonneg y,norm_nonneg (s.P d y),norm_nonneg (y-s.P d y)]
  refine (noExcess _ ?_).trans eq
  rw [eq]
  refine (((m.tr d).R x).le_of_opNorm_le ((m.tr d).normR x) _).trans ?_
  rw [one_mul]
  have h := (m.U (-x)).le_of_opNorm_le (ambient_contract m (-x)) (m.U x (s.P d v))
  rwa [← ContinuousLinearMap.mul_apply,← m.add,neg_add_cancel,m.zero,
    ContinuousLinearMap.one_apply,one_mul] at h

theorem Compose.cut_extensions (g : Generators m) (hd : 0 < d) (x : Spacetime) (v : H) :
    (m.tr d).L x v = m.U (-x) (s.P d v) - s.P d v + v ∧
    (m.tr d).R x v = m.U x (s.P d v) - s.P d v + v := by
  have q := cut_kernel g hd (v - s.P d v) (by rw [map_sub,s.cut.idem d hd.le,sub_self]) x
  rw [map_sub,cut_left m hd,map_sub,cut_right m hd] at q
  constructor
  · rw [sub_eq_iff_eq_add.mp q.1]
    abel
  · rw [sub_eq_iff_eq_add.mp q.2]
    abel

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {S : Spectral.Model H ν}

theorem Compose.canonical_translation (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (d : ℝ) (hd : 0 < d) : m.tr d = B.tr d := by
  have extTr {A C : Translations H} (l : A.L = C.L) (r : A.R = C.R) : A = C := by
    cases A
    cases C
    simp only [Translations.mk.injEq]
    exact ⟨l,r⟩
  apply extTr
  · funext x
    apply ContinuousLinearMap.ext
    intro v
    rw [(cut_extensions g hd x v).1,action,neg_neg,physical_cut g B action hd.le]
    rfl
  · funext x
    apply ContinuousLinearMap.ext
    intro v
    rw [(cut_extensions g hd x v).2,action,physical_cut g B action hd.le,Model.U,map_neg]
    rfl

#print axioms XuGap.Compose.translation_kernel
#print axioms XuGap.Compose.cut_kernel
#print axioms XuGap.Compose.cut_left
#print axioms XuGap.Compose.cut_right
#print axioms XuGap.Compose.cut_extensions
#print axioms XuGap.Compose.canonical_translation
end XuGap
