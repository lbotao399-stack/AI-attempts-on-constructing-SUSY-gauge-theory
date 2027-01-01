import ChargeLimit.GXLocal

/-! Actual complex Wilson entries admit both first derivatives and the mixed derivative at arbitrary incoming and outgoing momenta. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {f : ℂ → ℂ → ℂ} {α : ℂ} {p q : Fin 4}

lemma wilson_turn (c : Root) (i : Fin 4) (v u w : Space) (a b : Fin 4) (x y : ℂ) :
    wilsonEntry c i 1 v u w a b x y = wilsonEntry c i 1 v u (-w) a b y x := by
  have he (m n : Fin 4) : background i 1 w m n x y = background i 1 (-w) m n y x := by
    funext p
    simp only [background,neg_neg,add_comm]
  simp only [wilsonEntry,faces,he]

lemma wilson_row (c : Root) (i : Fin 4) (u w : Space) (a b : Fin 4) {v t : Space}
    (he : z 1 v = z 1 t) :
    wilsonEntry c i 1 v u w a b = wilsonEntry c i 1 t u w a b := by
  funext x y
  have hv (m n : Fin 4) : row c 1 v a m n = row c 1 t a m n := by
    funext p
    simp only [row,leg,he]
  simp only [wilsonEntry,faces,hv]

lemma wilson_cross (c : Root) (i : Fin 4) (v u w : Space) (a b : Fin 4) :
    ∃ d, Cross (wilsonEntry c i 1 v u w a b) d := by
  let l := charge c
  have ht := (Cross.sum fun m => Cross.sum fun n =>
    Cross.sum fun p => Cross.sum fun q =>
      (multiplier_cross l i 1 w m n p q).scale
        (star (leg 1 v a m n p) * leg 1 u b m n q)).scale (2:ℂ)⁻¹
  rw [entry_eq]
  unfold entry faces kernel
  simp only [div_eq_inv_mul]
  exact ⟨_,ht⟩

lemma wilson_local (c : Root) (i : Fin 4) (v u w : Space) (a b : Fin 4) :
    Local (wilsonEntry c i 1 v u w a b) := by
  obtain ⟨_,h⟩ := wilson_cross c i v u w a b
  obtain ⟨_,g⟩ := wilson_cross c i v u (-w) a b
  refine ⟨h.1,?_,h.2.differentiableAt⟩
  rw [show wilsonEntry c i 1 v u w a b 0 = fun y => wilsonEntry c i 1 v u (-w) a b y 0
    from funext fun y => wilson_turn c i v u w a b 0 y]
  exact g.1 0

end ChargeLimit.VectorLoop.FiniteDet
