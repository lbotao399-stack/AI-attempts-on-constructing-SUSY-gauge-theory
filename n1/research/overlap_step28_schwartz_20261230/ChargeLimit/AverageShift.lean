import ChargeLimit.AverageEquation
import ChargeLimit.AverageTrace

/-! Silent directions at the level of raw averaged data. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped InnerProductSpace
namespace ChargeLimit.Physical
namespace Moment

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
    {M : Functional}

theorem Represents.cost_average (h : Moment.Represents P T 6 M) (x : Fit) :
    cost M x = ∫ s, cost (value (T s)) x ∂P := by
  have ht := words_mono (by decide : 2 ≤ 6) (total_mem x)
  rw [cost,h.average ht]
  exact (integral_re (h.raw.integrable ht)).symm

theorem Represents.cost_zero (h : Moment.Represents P T 6 M)
    (hw : ∀ᵐ s ∂P, IsWightman (T s)) (x : Fit) :
    cost M x = 0 ↔ ∀ᵐ s ∂P, cost (value (T s)) x = 0 := by
  refine ⟨fun hz => ?_,fun he => by rw [h.cost_average]; exact integral_eq_zero_of_ae he⟩
  apply h.positive_zero (words_mono (by decide : 2 ≤ 6) (total_mem x)) hz
  filter_upwards [hw] with s W
  change 0 ≤ cost (value (T s)) x
  rw [cost_eq (kin W)]
  exact Cells.trace_nonneg ..

theorem Represents.cost_invisible (h : Moment.Represents P T 6 M)
    (hw : ∀ᵐ s ∂P, IsWightman (T s)) (x d : Fit) (ht : cost M d = 0) (c : ℂ) :
    cost M (x + c • d) = cost M x := by
  rw [h.cost_average,h.cost_average]
  apply integral_congr_ae
  filter_upwards [hw,(h.cost_zero hw d).mp ht] with s W hs
  rw [cost_eq (kin W)] at hs
  rw [cost_eq (kin W),cost_eq (kin W)]
  exact Cells.trace_invisible _ _ _ hs _

end Moment
namespace TestFamily
open Moment
variable (B : TestFamily) {R : QuantumTheory}

lemma insert_error (W : IsWightman R) (i : B.Insertion) (b : B.Code)
    (z y w t : ℂ) :
    B.errorAt (kin W) (⟨i.1,i.2.1,b,[]⟩,i.2.2) z y w t =
      element (B.insertOp i z y w t R) (B.spectator (kin W) b) (vacuum (kin W)) :=
  operator_value W _ _ _ (supported.compact (B.inside i.1 i.2.1.property)) _ _ _ _ _

theorem insert_mix (W : IsWightman R) (i : B.Insertion) (x d : Fit) (c t : ℂ)
    (ht : Cells.costTrace (kin W) d = 0)
    (hz : ∀ j, B.insertOp j (d 0) (d 1) (d 2) 0 R = 0) :
    B.insertOp i ((x+c•d) 0) ((x+c•d) 1) ((x+c•d) 2) t R =
      B.insertOp i (x 0) (x 1) (x 2) t R := by
  let a := x+c•d
  have hf := (B.insert_form i (a 0) (a 1) (a 2) t).sub
    (B.insert_form i (x 0) (x 1) (x 2) t)
  apply sub_eq_zero.mp
  apply hf.detect W
  intro u _ hu
  apply B.short_bras W _ _ _ u hu
  intro b _
  have he := B.error_mix W x d c t (⟨i.1,i.2.1,b,[]⟩,i.2.2) ht
    ((B.all_operators W _ _ _ _).mp hz)
  rw [B.insert_error W,B.insert_error W] at he
  rw [Pi.sub_apply,LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right]
  exact sub_eq_zero.mpr he

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
    {M : Functional}

theorem mean_operators (h : Moment.Represents P T 6 M) (hw : ∀ᵐ s ∂P, IsWightman (T s))
    (x : Fit) (t : ℂ) (ht : Moment.cost M x = 0) :
    (∀ q, B.momentError M q (x 0) (x 1) (x 2) t = 0) ↔
      ∀ᵐ s ∂P, ∀ i, B.insertOp i (x 0) (x 1) (x 2) t (T s) = 0 := by
  rw [B.mean_chosen h hw]
  apply eventually_congr
  filter_upwards [hw,(h.cost_zero hw x).mp ht] with s W h₀
  rw [cost_eq (kin W)] at h₀
  exact B.chosen_iff W _ _ _ _ h₀

theorem moment_mix (h : Moment.Represents P T 6 M) (hw : ∀ᵐ s ∂P, IsWightman (T s))
    (q : B.MomentEquation) (x d : Fit) (c t : ℂ) (ht : Moment.cost M d = 0)
    (hz : ∀ j, B.momentError M j (d 0) (d 1) (d 2) 0 = 0) :
    B.momentError M q ((x+c•d) 0) ((x+c•d) 1) ((x+c•d) 2) t =
      B.momentError M q (x 0) (x 1) (x 2) t := by
  unfold momentError
  refine h.congr (B.six q _ _ _ _) (B.six q _ _ _ _) ?_
  filter_upwards [hw,(h.cost_zero hw d).mp ht,(B.mean_operators h hw d 0 ht).mp hz] with s W h₀ hs
  rw [cost_eq (kin W)] at h₀
  simp only [value_eq (kin W),observable,Pi.mul_apply,B.insert_mix W q.1.val x d c t h₀ hs]

end TestFamily
end ChargeLimit.Physical
