import ColourDiagonal
import ContactSelection

/-! # Coincident insertions of one physical chiral bilinear -/
set_option maxHeartbeats 800000
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} (x : Lattice N) (u : Bool) (V : GaugeField (N*2))

theorem bilinear_colours :
    latticeField x V (.bilinear u) = 2*(colourPair ((x,u),0) +
      colourPair ((x,u),1) + colourPair ((x,u),2))-6 := by
  change plainBilinear x u - (6:ℕ) • (1:Grassmann N) = _
  have e := signedPair_colours (x,u)
  rw [Fin.sum_univ_three] at e
  rw [← e,signedPair_eq,two_mul,← add_smul,show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul,
    nsmul_eq_mul,mul_one]
  norm_num

private theorem common_colour_square (a : Fin 3) :
    colourPair ((x,u),a)^2 = 0 := by rw [sq,colourPair_square]

theorem contact_same_two :
    let B := latticeField x V (.bilinear u)
    2^2 * physicalContact (fun _ : Fin 2 => (x,u)) = B^2+4*B+12 := by
  dsimp only
  rw [bilinear_colours]
  exact colour_diagonal_two (x,u) (fun a => colourPair ((x,u),a))
    (fun _ j => colourPair_commute ((x,u),j) _) (common_colour_square x u)

theorem contact_same_three :
    let B := latticeField x V (.bilinear u)
    2^3 * physicalContact (fun _ : Fin 3 => (x,u)) = B^3+12*B^2+60*B+96 := by
  dsimp only
  rw [bilinear_colours]
  exact colour_diagonal_three (x,u) (fun a => colourPair ((x,u),a))
    (fun _ j => colourPair_commute ((x,u),j) _) (common_colour_square x u)

theorem contact_same_vanish {j : ℕ} (hj : 4 ≤ j) :
    2^j * physicalContact (fun _ : Fin j => (x,u)) = 0 :=
  colour_diagonal_vanish (x,u) (fun a => colourPair ((x,u),a)) hj

theorem contact_same_nilpotent : (latticeField x V (.bilinear u) + 6)^4 = 0 := by
  rw [bilinear_colours,sub_add_cancel]
  exact contact_fourth _ _ _ (colourPair_commute _ _) (colourPair_commute _ _)
    (colourPair_commute _ _) (common_colour_square x u 0)
    (common_colour_square x u 1) (common_colour_square x u 2)

theorem physical_cube_contact (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) {k : ℤ} (hk : latticeIndex cut U = 4*k) :
    let B := latticeField x V (.bilinear u)
    let G := gaussian (onSpin chargeConj * overlap cut U)
    berezin (G * B^3) = -12 * berezin (G * B^2) - 96 * berezin G := by
  intro B G
  have e : berezin (G * (B^3+12*B^2+60*B+96)) = 0 := by
    have h3 := contact_same_three x u V
    change 2^3 * physicalContact (fun _ : Fin 3 => (x,u)) = B^3+12*B^2+60*B+96 at h3
    rw [← h3,show (2:Grassmann N)^3 = 8 by norm_num,
      show (8:Grassmann N) = (8:ℕ) • 1 by norm_num [nsmul_eq_mul],
      smul_mul_assoc,one_mul,mul_smul_comm,map_nsmul]
    exact (congrArg ((8:ℕ) • ·)
      (physical_contact_odd cut U h hk (fun _ : Fin 3 => (x,u)) (by decide))).trans
        (smul_zero _)
  have hv : berezin (G * B) = 0 := bilinear_vanishes cut U h hk V x u
  rw [show (12:Grassmann N) = (12:ℕ) • 1 by norm_num [nsmul_eq_mul],
    show (60:Grassmann N) = (60:ℕ) • 1 by norm_num [nsmul_eq_mul],
    show (96:Grassmann N) = (96:ℕ) • 1 by norm_num [nsmul_eq_mul]] at e
  simp only [mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,map_add,map_nsmul,
    hv,smul_zero,add_zero] at e
  simp only [nsmul_eq_mul] at e
  push_cast at e
  linear_combination e

end
end Paper.Occupied
