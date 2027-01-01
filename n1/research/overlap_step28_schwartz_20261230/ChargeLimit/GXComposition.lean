import ChargeLimit.GXRealize

/-! The four coefficient matrices obey the jet product on the finite torus, with both intermediate shifts present. -/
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
variable {P : Jet I J} {Q : Jet J K}
  {f : ℝ → ℝ → Mat (M × I) (M × J)} {g : ℝ → ℝ → Mat (M × J) (M × K)}
variable {R S : Jet Sc Sc}

omit [Fintype I] [Fintype K] in
lemma flat_mul (P : Jet I J) (Q : Jet J K) (p : M → Space) (h : ℝ) :
    flat P p h * flat Q p h = flat (P.mul Q) p h := by
  rw [flat,flat,slot_mul]
  rfl

omit [Fintype I] [Fintype K] in
lemma move_mul (he : Routes p σ w) (hp : Period P h) (Q : Jet J K) :
    flat P p h * move Q p σ h w + move P p σ h w * flat Q p h =
      move (P.mul Q) p σ h w := by
  simp only [flat,move,slot_mul,Equiv.trans_refl,Equiv.refl_trans,Equiv.refl_apply,slot_add,
    Jet.mul,hp.base (he _)]

omit [Fintype I] [Fintype K] in
lemma pair_mul (he : Routes p σ w) (hp : Period P h) (Q : Jet J K) :
    flat P p h * pair Q p h w + pair P p h w * flat Q p h +
    move P p σ.symm h (-w) * move Q p σ h w + move P p σ h w * move Q p σ.symm h (-w) =
      pair (P.mul Q) p h w := by
  simp only [flat,move,pair,slot_mul,Equiv.refl_trans,Equiv.refl_apply,Equiv.self_trans_symm,
    Equiv.symm_trans_self,slot_add,Jet.mul,hp.hop (he _),hp.hop (he.rev _),sub_eq_add_neg]

lemma Realizes.mul [DecidableEq J] [DecidableEq K] (hf : Realizes f P p σ h w) (hg : Realizes g Q p σ h w)
    (he : Routes p σ w) (hp : Period P h) :
    Realizes (fun x y => f x y * g x y) (P.mul Q) p σ h w := by
  have hh := Data2.mul hf hg
  rw [flat_mul,add_comm (_ * _) (flat P p h * move Q p σ.symm h (-w)),move_mul he.rev hp,
    add_comm (_ * _) (flat P p h * move Q p σ h w),move_mul he hp] at hh
  rw [show pair P p h w * flat Q p h + move P p σ h w * move Q p σ.symm h (-w) +
        (move P p σ.symm h (-w) * move Q p σ h w + flat P p h * pair Q p h w) =
        pair (P.mul Q) p h w by rw [← pair_mul he hp]; abel] at hh
  exact hh

end ChargeLimit.VectorLoop.FiniteDet
