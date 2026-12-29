import XuGap.WardFrameLinear

/-!
# Spin rotation of a measured derivative at fixed links
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} {I : Type}

theorem inverse_charge : -(charge : Op n) * charge = 1 := by
  rw [neg_mul,charge_square,neg_neg]

theorem spin_pair_skew {b : Op n} (hb : (charge*b : Op n)ᵀ = -(charge*b : Op n))
    (f v df : I → Test (Slot n)) (dn : I → I → ℂ) (hd : ∀ i j, dn i j = -dn j i)
    (i j : I) :
    (physicalFrame n).gaugePair f v df (fun k => f k ᵥ* b) dn i j =
      -(physicalFrame n).gaugePair f v df (fun k => f k ᵥ* b) dn j i :=
  (physicalFrame n).gauge_skew f v df (fun k => f k ᵥ* b) dn hd
    (fun k l => response_pair charge_transpose inverse_charge hb (f k) (f l)) i j

theorem spin_inside {b : Op n} (hb : (charge*b : Op n)ᵀ = -(charge*b : Op n))
    (f v : I → Test (Slot n)) (z : I → I → ℂ)
    (df dv : I → Test (Slot n)) (dz : I → I → ℂ)
    (l : List I) (a da : Bra (Slot n)) :
    let P := physicalFrame n
    let L := spinMatrix P charge b
    let T := packet (P.entry f v) (P.joint f v z)
    let drift := fun i => f i ᵥ* b
    let Y := P.entry df (fun i => dv i + drift i)
    let j := P.gaugePair f v df drift dz
    Jet.dot (P.jetPacket f v z df dv dz l (a,da)) + L (T l a) =
      T l (da + L a) + shuffle T (variation Y j a) l := by
  have h := full_gauge_action (physicalFrame n) (frame_linear n) rfl
    charge_transpose inverse_charge hb f v z df dv dz 0 (a,da) l
  simp only [Frame.gaugeJet,Frame.jet_value,zero_smul,add_zero] at h
  exact h

#print axioms XuGap.Measured.inverse_charge
#print axioms XuGap.Measured.spin_pair_skew
#print axioms XuGap.Measured.spin_inside

end XuGap.Measured
