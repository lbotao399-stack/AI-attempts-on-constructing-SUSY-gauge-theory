import ChargeLimit.GXComposition
import ChargeLimit.GXJacobi

/-! For any operator realizing the jet, the mixed log determinant agrees with that of the polynomial pencil. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z)
variable {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [DecidableEq M]
  {σ τ : Equiv.Perm M} {p : M → Space} {u v w : Space} {h l : ℝ} {i j : Fin 4}
variable {P : Jet I I} {F : Symbol I} {f : ℝ → ℝ → Mat (M × I) (M × I)}

omit [Fintype M] [Fintype I] in
lemma backwards (he : Routes p σ w) (hp : Period P h) :
    move P p σ.symm h (-w) =
      back σ (fun k => P.hop 1 h (p k + w) (-w)) := by
  ext a b
  by_cases e : σ a.1 = b.1
  · have hv := hp.hop (he a.1) (-w)
    rw [e] at hv
    simp [move,back,slot,← Equiv.apply_eq_iff_eq_symm_apply,e,hv]
  simp [move,back,slot,← Equiv.apply_eq_iff_eq_symm_apply,e]

theorem replacement [DecidableEq I] (hf : Realizes f P p σ h w) (he : Routes p σ w)
    (hp : Period P h) (hi : ∀ u, P.base 1 h u * F 1 h u = 1)
    (ha : ∀ k, F 1 h (p (σ k)) = F 1 h (p k + w)) :
    Mixed (priceOf f) (∑ k, (price P F 1 h (p k) w).re) := by
  have ht : stay (fun k => F 1 h (p k)) * flat P p h = 1 := by
    rw [flat,slot_stay]
    exact ident (fun k => _root_.mul_eq_one_comm.mp (hi _))
  have hh := nonlinear hf ht
  rw [backwards he hp,pair,slot_stay] at hh
  change Mixed (priceOf f) ((stay _ * stay _ - stay _ * back σ _ *
    (stay _ * forth σ (fun k => P.hop 1 h (p k) w))).trace.re) at hh
  rw [Matrix.trace_sub,left,left_back,left_forth,trace_stay,trace_pair,← Finset.sum_sub_distrib,
    Complex.re_sum] at hh
  simp only [ha,Matrix.mul_assoc] at hh
  simp only [price,contact,bubble,Matrix.mul_assoc]
  exact hh

end ChargeLimit.VectorLoop.FiniteDet
