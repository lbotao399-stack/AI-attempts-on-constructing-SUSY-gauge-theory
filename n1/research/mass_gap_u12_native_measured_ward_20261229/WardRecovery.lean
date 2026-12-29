import XuGap.WardFactors

/-! # Recovery of the common measurement before taking the matrix element -/

noncomputable section
namespace XuGap.Measured

variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
variable (T : I → E →ₗ[R] E) (b : I → I → R)

/-- Only the symmetric part of the ordered pair coefficient is fixed by
the canonical anticommutation relation. -/
def Compatible (T : I → E →ₗ[R] E) (b : I → I → R) : Prop :=
  ∀ i j x, T i (T j x) + T j (T i x) = -(b i j + b j i) • x

theorem reverse_compatible (h : Compatible T b) :
    Compatible (fun i => -T i) (fun i j => b j i) := by
  intro i j x
  simp only [LinearMap.neg_apply, map_neg, neg_neg, h i j x]
  rw [add_comm (b i j)]

theorem recover_right (h : Compatible T b) (x : E) (l : List I) :
    shuffle (packet T b) (fun k => packet (fun i => -T i) (fun i j => b j i) k x) l =
      body x l := by
  have move (i j : I) (y : E) :
      (-T i) (T j y) = (b i j + b j i) • y - T j ((-T i) y) := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, sub_neg_eq_add]
    have a := h i j y
    rw [neg_smul] at a
    rw [← neg_eq_iff_eq_neg.mpr a]
    abel
  have e := packet_product T (fun i => -T i) b (fun i j => b j i)
    (fun i j => b i j + b j i) move x l
  simpa only [add_neg_cancel, sub_self, packet_body] using e

theorem recover_left (h : Compatible T b) (x : E) (l : List I) :
    shuffle (packet (fun i => -T i) (fun i j => b j i)) (fun k => packet T b k x) l =
      body x l := by
  simpa only [neg_neg] using recover_right _ _ (reverse_compatible T b h) x l

#print axioms XuGap.Measured.Compatible
#print axioms XuGap.Measured.reverse_compatible
#print axioms XuGap.Measured.recover_right
#print axioms XuGap.Measured.recover_left

end XuGap.Measured
