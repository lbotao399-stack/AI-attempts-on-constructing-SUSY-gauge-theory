import XuGap.WardTaperRegular

/-!
# A right-hand compression without the inverse of the old vacuum
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem aux_factor {R L H B O W : Matrix I I ℂ}
    (hb : B * R = L) (hh : B * L = H) (hw : raised R L O * W = L) :
    B * W = H * (1 - L*(O*W)) + L*(O*W) := by
  have hd : W - (R-L*L)*(O*W) = L := by
    rw [raised,base,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] at hw
    exact hw
  have he := congrArg (B * ·) hd
  change B*(W-(R-L*L)*(O*W)) = B*L at he
  rw [Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_sub,hb,← Matrix.mul_assoc B L L,hh] at he
  rw [sub_eq_iff_eq_add.mp he]
  noncomm_ring

theorem transport {R L H B O O' W Y : Matrix I I ℂ}
    (hb : B * R = L) (hh : B * L = H) (hw : raised R L O * W = L)
    (hd : R*(O-O') = L*Y*B) :
    base R O' * W =
      L*((1+Y*H)*(1-L*(O*W)) + Y*(L*(O*W))) := by
  have hs : base R O' = raised R L O - L*L*O + L*Y*B := by
    rw [← hd,raised,base,base]
    noncomm_ring
  rw [hs,Matrix.add_mul,Matrix.sub_mul,hw,Matrix.mul_assoc (L*Y) B W,
    aux_factor hb hh hw]
  noncomm_ring

theorem volume_transport {A W L F : Matrix I I ℂ} (hw : A * W = L)
    (hl : IsUnit L.det) {X : Matrix I I ℂ} (hx : X*W = L*F) :
    X.det = A.det * F.det := by
  have ha := congrArg Matrix.det hw
  have hb := congrArg Matrix.det hx
  rw [Matrix.det_mul] at ha
  rw [Matrix.det_mul,Matrix.det_mul] at hb
  have h : W.det ≠ 0 := right_ne_zero_of_mul (show A.det*W.det ≠ 0 by rw [ha]; exact hl.ne_zero)
  apply mul_right_cancel₀ h
  rw [hb,← ha]
  ring

#print axioms XuGap.WardTaper.aux_factor
#print axioms XuGap.WardTaper.transport
#print axioms XuGap.WardTaper.volume_transport

end XuGap.WardTaper
