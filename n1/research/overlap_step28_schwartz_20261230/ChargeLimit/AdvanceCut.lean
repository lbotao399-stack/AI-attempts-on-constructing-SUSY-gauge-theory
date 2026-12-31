import ChargeLimit.TotalFrequency

/-! Common translation in Euclidean time at *each* cutoff. This
permits placing the reflection plane halfway across the gap while
keeping the original two-point observable. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform Complex
open scoped FourierTransform SchwartzMap Real
namespace ChargeLimit.Ordered
open Tubes Physical GNS
variable {D : Data} {k : ℕ} {l : Fin k → Paper.Field}
  {f : Fin k → Test}

def Data.momentum (D : Data) (l : Fin k → Paper.Field) : Functional k :=
  frequency (distribution D.moment l)

namespace WightmanData
variable (p : WightmanData D)
include p

lemma restricted (l : Fin k → Paper.Field) : Restricted (D.momentum l) := by
  let W := p.wightman p.energy
  rw [Data.momentum,← p.number (kinBase (base W))]
  exact (represents_distribution (base W) l).restricted W.spectrum

lemma transform (l : Fin k → Paper.Field) (u : Fin k → Test) :
    D.moment (tuple l (fun j => 𝓕 (u j))) = D.momentum l (productTest u) := by
  rw [Data.momentum,← p.number (kinBase p.baseModel)]
  exact ((represents_distribution p.baseModel l) _ _ (fourier_product u)).symm

lemma cut_advance (l : Fin k → Paper.Field) (hf : ∀ j, HasCompactSupport (⇑(f j)))
    (n : ℕ) (t : ℝ) :
    D.moment (cutWord l (f:=fun j => advance t (f j)) (fun j => advance_compact t (hf j)) n) =
      D.moment (cutWord l hf n) := by
  unfold cutWord waveTest
  rw [p.transform,p.transform]
  apply (p.restricted l).common_time t
  intro ξ
  have hc : tailSum k 0 ξ 3 = ∑ j, ξ j 3 := by
    change clock (tailSum k 0 ξ) = _
    simp only [tailSum_apply,Nat.zero_le,if_true,map_sum]
    rfl
  rw [product_apply,product_apply,hc,ofReal_sum,Finset.mul_sum,Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => integralWave_advance t (node_pos n) (hf j) _

end WightmanData
end ChargeLimit.Ordered
