import SelectedSector.Interpolation
import XuGap.ProbeSum

/-! For a finite candidate space of local fields, separation on
all actual labels suffices to detect membership. No inner product
on the label space and no complete topological dual are used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {V I D : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] {p : Separated I V} {L : I → ℝ → SpherePair V}
    (w : ProbeSum p L)

include w in
theorem subtract_tests {k : Type} (i : I) (j : k → I) (a : k → ℂ) (t : Finset k) :
    ∃ r, ∀ v, p.eval r v = p.eval i v - ∑ x ∈ t, a x * p.eval (j x) v := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨i,fun v => by simp⟩
  | @insert x t hx step =>
    obtain ⟨r,hr⟩ := step
    refine ⟨w.mix 1 (-a x) r (j x),fun v => ?_⟩
    rw [w.one,hr,one_smul,smul_eq_mul,Finset.sum_insert hx]
    ring

include w in
theorem separated_range (f : D →ₗ[ℂ] V) (v : V)
    (h : ∀ i, (∀ d, p.eval i (f d) = 0) → p.eval i v = 0) :
    ∃ d, f d = v := by
  let r := fun i => (p.eval i).comp f
  obtain ⟨a⟩ := interpolation_exists r
  refine ⟨a.apply (fun j => p.eval j v),p.detects ?_⟩
  intro i
  let c := fun m => r i (a.read (Pi.basisFun ℂ _ m))
  obtain ⟨k,hk⟩ := subtract_tests w i a.pick c Finset.univ
  have z : ∀ d, p.eval k (f d) = 0 := by
    intro d
    rw [hk,sub_eq_zero]
    change r i d = ∑ m, c m * r (a.pick m) d
    exact ((a.exact d i).symm.trans (a.linear i _)).trans
      (Finset.sum_congr rfl (fun m _ => mul_comm _ _))
  have hv := h k z
  rw [hk,sub_eq_zero] at hv
  exact ((a.linear i _).trans (Finset.sum_congr rfl (fun m _ => mul_comm _ _))).trans hv.symm

#print axioms XuGap.SelectedSector.subtract_tests
#print axioms XuGap.SelectedSector.separated_range
end XuGap.SelectedSector
