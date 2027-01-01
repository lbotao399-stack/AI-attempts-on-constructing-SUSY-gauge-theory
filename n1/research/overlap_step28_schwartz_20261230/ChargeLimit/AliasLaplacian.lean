import ChargeLimit.AliasParity

/-! The fine four-dimensional Laplacian on a signed transverse component. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}

def stencil (d : Fin 4) (f : Scalar N) (x : Sites N) :=
  2*f x - f (x+unitStep d) - f (x-unitStep d)

lemma stencil_eq (f : Scalar N) (d : Fin 4) (x : Sites N) :
    back d (diff d f) x = stencil d f x := by
  simp only [stencil,Whitney.back,Whitney.translate,diff,Pi.sub_apply,← sub_eq_add_neg]
  rw [sub_add_cancel]
  ring

lemma full (f : Scalar N) (x : Sites N) : lap f x = ∑ d, stencil d f x := by
  simp only [lap,Finset.sum_apply,stencil_eq]

lemma signed_part (h : Wave j t f) (hd : d ≠ j) (a : Sign d r (parity k l s u)) (y : Sites (N*2)) :
    stencil d (sector j k l t s u f) y = (2 - 2*r) * sector j k l t s u f y := by
  obtain ⟨hp,hm⟩ := signed h hd a y
  rw [stencil,hp,hm]
  ring

lemma reduced (F : Frame i j k l) (h : Wave j t f) (a : s^2 = 1) (a' : u^2 = 1)
    (y : Sites (N*2)) :
    let v := sector j k l t s u f
    lap v y = (2 + gap s u) * v y - v (y+unitStep j) - v (y-unitStep j) := by
  dsimp only
  rw [full,F.sum,signed_part h F.ij (off F.ik F.il s u),
    signed_part h F.jk.symm (left F.kl a u),signed_part h F.jl.symm (right F.kl s a'),stencil,gap]
  ring

end ChargeLimit.AxialSchur
