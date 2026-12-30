import SignedRows.EndCaps
import SignedRows.SquarePaths

/-! Starting from one scaled inverse, the two open bounds and the internal square bound use the advertised powers of the square root of the blocking length. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J] {α c R : ℝ}
  {l : F → ℝ} {r : G → ℝ} {t : J → ℝ} {X : Paths Ω α (F ⊕ G) J}

variable {B : Paths Ω α F F} {AF : Paths Ω α J F} {AG : Paths Ω α J G}
  (hh : weighted X.price (Sum.elim (fun _ => 1) (fun _ => R^4)) t (2*c))
  (sq : relativeBoth X.price (Sum.elim (fun _ => 1) (fun _ => R^4)) t (4*c^2/R^2))
  (p : 0 < R) (dc : 1 ≤ c) (hc : B.both c)
  (f : weighted AF.price t (fun _ => 1) (c*R))
  (g : weighted AG.price t (fun _ => R^4) c)

include hh p dc f in
theorem particle_caps :
    (X.lower.mul AF).cap (2*c^3*R^5) ∧ (X.lower.mul AF).transpose.cap (2*c^3/R^3) := by
  have z := hh.split.2.product f
  have e : 2*c*(c*R) ≤ 2*c^3*R := by
    rw [show 2*c*(c*R) = 2*c^2*R by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ dc (by norm_num : 2 ≤ 3)) (by norm_num)) p.le
  apply coarse_to_fine _ p
  rw [Paths.mul_price]
  exact z.mono e

include hh p dc hc g in
theorem hole_caps :
    ((B.mul (X.upper.scale (R:ℂ))).mul AG).cap (2*c^3/R^3) ∧
      ((B.mul (X.upper.scale (R:ℂ))).mul AG).transpose.cap (2*c^3*R^5) := by
  apply fine_to_coarse _ p
  rw [Paths.mul_price,Paths.mul_price,show 2*c^3*R = c*(R*(2*c))*c by ring]
  exact ((uniform hc (zero_le_one.trans dc)).product (hh.split.1.scale p.le)).product g

include sq p dc hc f in
theorem internal_caps :
    squareBoth ((B.mul (X.upper.scale (R:ℂ))).mul AF).price (4*c^4) := by
  apply relativeBoth.ordinary
  have e : c*(R*(4*c^2/R^2))*(c*R) = 4*c^4 := by field_simp
  rw [Paths.mul_price,Paths.mul_price,← e]
  exact ((sq.fine.scale p.le).left (uniform hc (zero_le_one.trans dc))).right f

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.particle_caps
#print axioms XuGap.SignedRows.hole_caps
#print axioms XuGap.SignedRows.internal_caps
