import WilsonCompare.Square

/-! Two small endpoints leave a quantitative reserve on the entire segment. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I : Type} [Fintype I] [DecidableEq I]

structure Gram (A : Matrix I I ℂ) (r : ℝ) : Prop where
  herm : A.IsHermitian
  witness : ∃ P E : Matrix I I ℂ, P.PosSemidef ∧ ‖P‖ ≤ 48 ∧ ‖E‖ ≤ r ∧ A^2 = 1 + P + E

variable {A B : Matrix I I ℂ}

theorem interpolate (a : Gram A (5/8)) (b : Gram B (5/8))
    (s : ‖A-B‖ ≤ 1/2) {t : ℝ} (p : t ∈ Icc (0:ℝ) 1) :
    Gram (blend A B t) (11/16) := by
  obtain ⟨P,E,x,u,i,e⟩ := a.witness
  obtain ⟨Q,F,y,v,j,f⟩ := b.witness
  refine ⟨hermitian_blend a.herm b.herm t,
    blend P Q t,blend E F t - (t*(1-t)) • (A-B)^2,
    positive_blend x y p,norm_blend u v p,?_,parts t e f⟩
  exact (norm_sub_le _ _).trans ((add_le_add (norm_blend i j p)
    (correction s p)).trans (by norm_num))

variable [Nonempty I]

theorem Gram.cover {r : ℝ} (a : Gram A r) (b : r ≤ 3/4) : Covered A := by
  obtain ⟨P,E,x,u,i,e⟩ := a.witness
  refine ⟨a.herm,slack_norm_from_gram A P E x u (i.trans b) e,?_⟩
  have m := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [a.herm.eq,←pow_two,←pow_two,e] at m
  rw [← m]
  have h := (norm_add_le (1+P) E).trans (add_le_add (norm_add_le 1 P) i)
  rw [norm_one] at h
  linarith

theorem near (a : Gram A (5/8)) (b : Gram B (5/8)) (s : ‖A-B‖ ≤ 1/2) :
    signIndex A = signIndex B := by
  let T : Set.Icc (0:ℝ) 1 → Matrix I I ℂ := fun t => blend A B t.val
  have c : Continuous T := (continuous_blend A B).comp continuous_subtype_val
  have m (t : Set.Icc (0:ℝ) 1) : Covered (T t) :=
    (interpolate a b s t.property).cover (by norm_num)
  have e := IndexTransport.path T m c ⟨0,by simp⟩ ⟨1,by simp⟩
  simpa only [T,blend_zero,blend_one] using e

end WilsonCompare

#print axioms WilsonCompare.interpolate
#print axioms WilsonCompare.Gram.cover
#print axioms WilsonCompare.near
