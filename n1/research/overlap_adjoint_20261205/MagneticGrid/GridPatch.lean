import GridSquare
import HaarVolume

/-!
# Uniform plaquette control on the whole open product of link balls
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental plaquette)
variable {n : ℕ} [NeZero n]

theorem special_link (v : SU2) : SU (unitaryLink v) := ⟨v.val.property.1,v.property⟩

theorem mul_chord (a b c d : U) (h : SU a) (k : SU d) :
    ‖(↑(a*b):Mat) - ↑(c*d)‖ ≤ ‖(a:Mat)-c‖ + ‖(b:Mat)-d‖ := by
  simp only [Units.val_mul]
  rw [show (a:Mat)*b - (c:Mat)*d = ((a:Mat)-c)*(d:Mat) + (a:Mat)*((b:Mat)-d)
    by rw [sub_mul,mul_sub]; abel]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_mul_le _ _).trans_eq (by rw [special_norm _ k,mul_one]))
    ((norm_mul_le _ _).trans_eq (by rw [special_norm _ h,one_mul]))

theorem inv_chord (a b : U) (h : SU a) (k : SU b) :
    ‖(↑a⁻¹:Mat)-↑b⁻¹‖ ≤ ‖(a:Mat)-b‖ := by
  have e : (↑a⁻¹:Mat)-↑b⁻¹ = (↑a⁻¹:Mat)*((b:Mat)-a)*(↑b⁻¹:Mat) := by
    rw [mul_sub,sub_mul,mul_assoc,show (b:Mat)*(↑b⁻¹:Mat)=1 from b.val_inv,
      show (↑a⁻¹:Mat)*(a:Mat)=1 from a.inv_val,mul_one,one_mul]
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  rw [special_norm _ (SU_inv k),mul_one]
  refine (norm_mul_le _ _).trans_eq ?_
  rw [special_norm _ (SU_inv h),one_mul,norm_sub_rev]

theorem conjugate_chord (a b g : U) (k : SU g) :
    ‖(↑(g*a*g⁻¹):Mat)-↑(g*b*g⁻¹)‖ ≤ ‖(a:Mat)-b‖ := by
  simp only [Units.val_mul,←sub_mul,←mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [special_norm _ (SU_inv k),mul_one]
  exact (norm_mul_le _ _).trans_eq (by rw [special_norm _ k,one_mul])

theorem cover_step (A B : Config n) (r : ℝ) (p : A ∈ patch B r)
    (x : Site n) (i j : Fin 4) :
    ‖(coverSquare A x i j:Mat)-↑(coverSquare B x i j)‖ ≤ 4*r := by
  have q := (patch_mem A B r).mp p
  let f (V : Config n) (k l : Fin 4) :=
    gamma (wind x k)*unitaryLink (V (advance x k,l))*(gamma (wind x k))⁻¹
  have u (V : Config n) (k l : Fin 4) : SU (f V k l) :=
    SU_mul (SU_mul (gamma_SU _) (special_link _)) (SU_inv (gamma_SU _))
  have z (k l : Fin 4) : ‖(f A k l:Mat) - ↑(f B k l)‖ ≤ r :=
    (conjugate_chord _ _ _ (gamma_SU _)).trans (q (advance x k,l)).le
  let g (V : Config n) (k : Fin 4) := unitaryLink (V (x,k))
  have a (k : Fin 4) : SU (g A k) := special_link _
  have b (k : Fin 4) : ‖(g A k:Mat) - ↑(g B k)‖ ≤ r := (q (x,k)).le
  have d := (mul_chord _ _ _ _ (a i) (u B i j)).trans (add_le_add (b i) (z i j))
  have e := (inv_chord _ _ (u A j i) (u B j i)).trans (z j i)
  have t := (mul_chord _ _ _ _ (SU_mul (a i) (u A i j)) (SU_inv (u B j i))).trans
    (add_le_add d e)
  have l := (inv_chord _ _ (a j) (special_link (B (x,j)))).trans (b j)
  have m := (mul_chord _ _ _ _ (SU_mul (SU_mul (a i) (u A i j)) (SU_inv (u A j i)))
    (SU_inv (special_link (B (x,j))))).trans (add_le_add t l)
  rw [show 4*r=r+r+r+r by ring]
  exact m

theorem patch_bound (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (A : Config n),
      A ∈ patch (reference ε n) ((n:ℝ)⁻¹^4) → ∀ (x : Site n) (i j : Fin 4), i ≠ j →
      ‖(coverSquare A x i j:Mat)-1‖ ≤ C*(n:ℝ)⁻¹^2 := by
  obtain ⟨C,p,b⟩ := reference_uniform ε
  refine ⟨C+4,by positivity,?_⟩
  intro n _ A h x i j ne
  have d : (n:ℝ)⁻¹^4 ≤ (n:ℝ)⁻¹^2 :=
    pow_le_pow_of_le_one (mesh_range n).1 (mesh_range n).2 (by decide)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (coverSquare (reference ε n) x i j:Mat) _).trans ?_
  rw [add_mul,add_comm (C*_)]
  exact add_le_add ((cover_step _ _ _ h x i j).trans (by gcongr)) (b n x i j ne)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.special_link
#print axioms XuGap.MagneticGrid.mul_chord
#print axioms XuGap.MagneticGrid.inv_chord
#print axioms XuGap.MagneticGrid.conjugate_chord
#print axioms XuGap.MagneticGrid.cover_step
#print axioms XuGap.MagneticGrid.patch_bound
