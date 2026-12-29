import XuGap.Sprint42RawTraceDeletion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

/-!
At one gauge configuration, derive the raw constant-profile contraction
from the centered deletion rule. C is the invertible charge matrix, CD
is skew, F and P are undivided four- and two-letter coefficients. D can
be singular. The equations below concern the unprojected insertion, whose
neutral projection has the same value beside the two charged bilinears.
-/
noncomputable section
namespace XuGap.Sprint42.Deletion
open scoped Matrix
variable {k ι : Type*} [CommRing k] [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι k

theorem kernel_identities (C D : M) (unitC : IsUnit C.det)
    (skewC : Cᵀ = -C) (skewCD : (C*D)ᵀ = -(C*D)) :
    let K := (1-D) * C⁻¹
    C*K = 1-Dᵀ ∧ Kᵀ = -K := by
  have adj : Dᵀ * C = C * D := by
    rw [Matrix.transpose_mul, skewC, mul_neg, neg_inj] at skewCD
    exact skewCD
  have first : C * ((1-D)*C⁻¹) = 1-Dᵀ := by
    rw [← mul_assoc, mul_sub, mul_one, ← adj, sub_mul, mul_assoc,
      Matrix.mul_nonsing_inv C unitC, mul_one]
  refine ⟨first, ?_⟩
  have transposed := congrArg Matrix.transpose first
  rw [Matrix.transpose_mul, skewC, mul_neg, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_transpose] at transposed
  have ht := congrArg (fun A : M => A * C⁻¹) transposed
  dsimp only at ht
  rw [neg_mul, Matrix.mul_nonsing_inv_cancel_right C _ unitC, neg_eq_iff_eq_neg] at ht
  exact ht

/-- The self bracket in Xᵀ C (DX). The sign is from moving DX past X. -/
def self (C K : M) : k := -∑ s, ∑ i, C s i * K i s

/-- Insert Xᵀ C DX. Moving DX to the front and deleting successively
from (s,a,b,c,d) gives the signs -,+,-,+,-. -/
def inserted (C K : M) (F : ι → ι → ι → ι → k) (a b c d : ι) : k :=
  ∑ s, ∑ i, C s i * (-(K i s * F a b c d) + K i a * F s b c d -
    K i b * F s a c d + K i c * F s a b d - K i d * F s a b c)

def single (C K : M) (f : ι → k) (a : ι) : k :=
  ∑ s, ∑ i, C s i * (K i a * f s)

theorem single_exact (C D K : M) (h : C*K = 1-Dᵀ) (f : ι → k) (a : ι) :
    single C K f a = f a - (D *ᵥ f) a := by
  have hh : single C K f a = ((C*K)ᵀ *ᵥ f) a := by
    simp only [single, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
      Finset.sum_mul, mul_assoc]
  rw [hh, h, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]

/-- The assumptions on F are the one-deletion identity on three letters
and the three CAR reorderings for the chosen monomial. -/
theorem insertion_exact (C D K : M) (h : C*K = 1-Dᵀ)
    (P : ι → ι → k) (F : ι → ι → ι → ι → k)
    (law : ∀ i a b c, (D *ᵥ fun s => F s a b c) i = front K P i a b c)
    (a b c d : ι) (hb : F b a c d = -F a b c d)
    (hc : F c a b d = F a b c d) (hd : F d a b c = -F a b c d) :
    inserted C K F a b c d - self C K * F a b c d =
      hit K P (F a b c d) a b c d := by
  have expansion : inserted C K F a b c d =
      self C K * F a b c d + single C K (fun s => F s b c d) a -
      single C K (fun s => F s a c d) b + single C K (fun s => F s a b d) c -
      single C K (fun s => F s a b c) d := by
    simp only [inserted, self, single, mul_sub, mul_add, mul_neg, neg_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_mul, mul_assoc]
  rw [expansion]
  simp only [single_exact C D K h, law, hb, hc, hd, hit]
  abel

/-- Raw overlap result in ordered physical stencil coordinates. The only
charge input is on two letters. No separation hypothesis occurs. -/
theorem literal_charged_trace (C D : M) (unitC : IsUnit C.det)
    (skewC : Cᵀ = -C) (skewCD : (C*D)ᵀ = -(C*D))
    (P : ι → ι → k) (F : ι → ι → ι → ι → k)
    (law : ∀ i a b c, (D *ᵥ fun s => F s a b c) i =
      front ((1-D)*C⁻¹) P i a b c)
    (ch : ι → Bool) (charge : ∀ i j, ch i = ch j → P i j = 0)
    (a b c d : ι) (hb : F b a c d = -F a b c d)
    (hc : F c a b d = F a b c d) (hd : F d a b c = -F a b c d)
    (ab : ch a = ch b) (cd : ch c = ch d) :
    let K := (1-D)*C⁻¹
    inserted C K F a b c d - self C K * F a b c d =
      4 * F a b c d + 2 * cross K P a b c d := by
  let K := (1-D)*C⁻¹
  have hk : C*K = 1-Dᵀ ∧ Kᵀ = -K := kernel_identities C D unitC skewC skewCD
  have hs : ∀ i j, K j i = -K i j := fun i j => congrArg (fun A : M => A i j) hk.2
  exact (insertion_exact C D K hk.1 P F law a b c d hb hc hd).trans
    (charged_hit K P hs ch charge _ ab cd)

end XuGap.Sprint42.Deletion

#print axioms XuGap.Sprint42.Deletion.kernel_identities
#print axioms XuGap.Sprint42.Deletion.single_exact
#print axioms XuGap.Sprint42.Deletion.insertion_exact
#print axioms XuGap.Sprint42.Deletion.literal_charged_trace
