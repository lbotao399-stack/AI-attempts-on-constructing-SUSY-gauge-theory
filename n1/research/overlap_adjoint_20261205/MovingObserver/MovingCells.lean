import MovingFiber

/-! Joint variation with arbitrary coupled height cells and weights.
No measurable space or cardinality assumption on the cell labels. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

open scoped Matrix.L2OpNorm
variable {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Config n)

variable {τ : Type*} [DecidableEq τ] (d : ℕ)
  (cell : Plan d → Ω → (Fin d → ℝ) → τ) (t : Ω → Finset τ)

theorem measurable_cells (hd : Measurable (fun ω => overlap (g ω)))
    (F : Plan d → Ω → (Fin d → ℝ) → ℂ)
    (hF : ∀ p, ∀ w : Ω → Fin d → ℝ, (∀ i, Measurable fun ω => w ω i) →
      Measurable fun ω => F p ω (w ω))
    (hc : ∀ p q, MeasurableSet {u : Ω × (Fin d → ℝ) × (Fin d → ℝ) |
      cell p u.1 u.2.1 = cell q u.1 u.2.2})
    (ht : ∀ ω, ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (g ω)),
      cell p ω f ∈ t ω) :
    Measurable (fun ω => ∑ b ∈ t ω, ‖∑ p ∈ plans d,
      ∑ f ∈ Fintype.piFinset (fun _ : Fin d => heights (g ω)) with cell p ω f = b,
        F p ω f‖) := by
  let S := fun ω => Fintype.piFinset (fun _ : Fin d => heights (g ω))
  let b := fun ω (x : Plan d × (Fin d → ℝ)) => cell x.1 ω x.2
  let X := fun ω (x : Plan d × (Fin d → ℝ)) => F x.1 ω x.2
  have hb (ω) : ∀ x ∈ plans d ×ˢ S ω, b ω x ∈ t ω := by
    intro x hx
    exact ht ω _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
  have he (ω) := fiber_average (plans d ×ˢ S ω) (t ω) (b ω) (X ω) (hb ω)
  simp only [sum_filter,sum_product,b,X] at he
  simp only [sum_filter]
  change Measurable (fun ω => ∑ j ∈ t ω, ‖∑ p ∈ plans d, ∑ f ∈ S ω,
    if cell p ω f = j then F p ω f else 0‖)
  simp only [he]
  refine Finset.measurable_sum _ ?_
  intro q _
  apply measurable_real_tuple g hd d
  intro y hy
  have hy' : Measurable y := measurable_pi_iff.mpr hy
  have hm (p) (x : Ω → Fin d → ℝ) (hx : ∀ i, Measurable fun ω => x ω i) :
      MeasurableSet {ω | cell p ω (x ω) = cell q ω (y ω)} :=
    (hc p q).preimage (measurable_id.prodMk ((measurable_pi_iff.mpr hx).prodMk hy'))
  refine Measurable.div (Measurable.norm (Finset.measurable_sum _ ?_)) (Finset.measurable_sum _ ?_)
  · intro p _
    apply measurable_tuple g hd d
    intro x hx
    exact Measurable.ite (hm p x hx) (hF p x hx) measurable_const
  · intro p _
    apply measurable_real_tuple g hd d
    intro x hx
    exact Measurable.ite (hm p x hx) measurable_const measurable_const

#print axioms XuGap.MovingObserver.measurable_cells

end XuGap.MovingObserver
