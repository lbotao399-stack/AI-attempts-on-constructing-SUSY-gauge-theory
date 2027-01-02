import PriceCorrection

/-! # Signed frame identities for the face correction -/

namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup

variable {G : Gauge} {n : Side}

private theorem priceCorrection_frame (f : ℝ → ℝ) (c : ℝ) (i : Key n) (U : Config G n) :
    priceCorrection G f c i.positive U = priceCorrection G f c i.root (i.frame U) := by
  have hchord := Face.send_price U i.root i.1 i.native G.chord G.chord_inv
    (fun k g => G.chord_conj g k)
  simp only [priceCorrection, Pi.sub_apply, Pi.smul_apply, priceFace, Key.positive,
    Key.frame, hchord, residual_send]

theorem priceCorrection_oriented (f : ℝ → ℝ) (c : ℝ) (s : Signed) (x : Site n)
    (i : Key n) (U : Config G n) :
    priceCorrection G f c (Key.perm s x i).positive U =
      priceCorrection G f c i.positive (pull s x U) := by
  rw [priceCorrection_frame f c (Key.perm s x i), Key.oriented]
  exact (priceCorrection_frame f c i (pull s x U)).symm

/-- At a fixed orientation the positive faces occur exactly once. The shift
converts the base of the local frame to the base of the transported face. -/
private theorem priceKey_channel (W : WilsonStartup.Cell n → ℝ)
    (s : Signed) :
    (∑ p : WilsonStartup.Cell n, W (Key.positive (s, p))) =
      ∑ p : WilsonStartup.Cell n, W p := by
  let e : Equiv.Perm (WilsonStartup.Cell n) := Equiv.ofBijective (Face.send s (0 : Site n))
    ⟨Face.injective_send s 0, Finite.injective_iff_surjective.mp (Face.injective_send s 0)⟩
  have h (p : WilsonStartup.Cell n) : Key.positive (s, Key.shift s p) = e p := by
    change Face.send s (affine s (0 : Site n) p.1) (0, p.2) = Face.send s (0 : Site n) p
    simp only [Face.send, Face.lower, affine, Signed.act_zero, zero_add]
  rw [← Equiv.sum_comp (Key.shift s) (fun p : WilsonStartup.Cell n =>
    W (Key.positive (s, p)))]
  simp_rw [h]
  exact Equiv.sum_comp e W

theorem priceKey_sum (W : WilsonStartup.Cell n → ℝ) :
    share * (∑ i : Key n, W i.positive) = ∑ p : WilsonStartup.Cell n, W p := by
  rw [Fintype.sum_prod_type (fun i : Key n => W i.positive)]
  simp_rw [priceKey_channel W]
  exact fair _

theorem priceCorrection_sum (f : ℝ → ℝ) (c : ℝ) (U : Config G n) :
    share * (∑ i : Key n, priceCorrection G f c i.positive U) =
      ∑ p : WilsonStartup.Cell n, priceCorrection G f c p U := by
  exact priceKey_sum (fun p => priceCorrection G f c p U)

end Paper.Occupied
