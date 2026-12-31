import SectorGap.QuarticWeight
import LatticeDag.OneMap

/-!
# Cutoff powers and a uniform field map

Every nonzero entry of the correction goes from weight 12 to weight 6.
The extra factor a⁻³ therefore uses exactly the permitted cutoff power
at every derivative of the test function.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Quartic

def scale (a : ℝ) : ℂ := (a ^ (-3 : ℝ) : ℝ)

theorem price (a : ℝ) (ha : 0 < a) (t : ℝ) :
    ‖scale a‖ * a ^ (t + 12/2) = a ^ (t + 6/2) := by
  rw [scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ha _),
    ← Real.rpow_add ha]
  congr 1
  ring

variable {tr : Trajectory} (R : Renormalization tr)

def exponent (ε : ℝ) (n : ℕ) (γ : List (Fin 4)) (l : List Factor) :=
  -ε - ((n : ℝ) - 2 * γ.length - wordWeight l) / 2

theorem power_drop (ε : ℝ) (n : ℕ) (γ : List (Fin 4)) (l : List Factor)
    (h : wordWeight l = 6) (v : Four) (N : ℕ) :
    ‖scale (tr.a N)‖ * tr.a N ^ exponent ε n γ (letters v) = tr.a N ^ exponent ε n γ l := by
  convert price _ (tr.a_pos N) (-ε - ((n : ℝ) - 2 * γ.length)/2) using 2 <;>
    simp only [exponent,h,weight] <;> push_cast <;> congr 1 <;> ring

theorem corrected_bound (c : ℂ) (n : ℕ) (V : Label) (hv : V ∈ Label.dim n)
    (γ : List (Fin 4)) (l : List Factor) (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℝ, ∀ i N, ‖coeffL l ((c * scale (tr.a N)) • trace (R.ren i N V γ))‖ ≤
      D * tr.a N ^ exponent ε n γ l := by
  by_cases h : wordWeight l = 6
  · choose C hC using (fun v : Four => R.ren_bound n V hv γ (letters v) ε he)
    refine ⟨∑ v, ‖c‖ * C v * ‖coeffL l (term (letters v))‖,fun i N => ?_⟩
    rw [finite,Finset.smul_sum,map_sum,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    have b : ‖coeffL (letters v) (R.ren i N V γ)‖ ≤
        C v * tr.a N ^ exponent ε n γ (letters v) := hC v i N
    simp only [map_smul,smul_eq_mul,norm_mul,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b (mul_nonneg (norm_nonneg c) (norm_nonneg (scale (tr.a N)))))
      (norm_nonneg (coeffL l (term (letters v))))).trans ?_
    rw [← power_drop (tr := tr) ε n γ l h v N]
    exact le_of_eq (by ring)
  · exact ⟨0,fun i N => by rw [map_smul,range_coeff l h,smul_zero,norm_zero,zero_mul]⟩

def transform (c : ℂ) : Renormalization tr where
  ren i N := (Finsupp.mapRange.linearMap (adjust (c * scale (tr.a N)))).comp (R.ren i N)
  ren_dim i N n V h γ := preserves _ (R.ren_dim i N n V h γ)
  ren_bound n V h γ l ε he := by
    obtain ⟨C,a⟩ := R.ren_bound n V h γ l ε he
    obtain ⟨D,b⟩ := corrected_bound R c n V h γ l ε he
    refine ⟨C+D,fun i N => ?_⟩
    change ‖coeffL l (adjust _ (R.ren i N V γ))‖ ≤ _
    rw [adjust_apply,map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (a i N) (b i N))

theorem coefficients (c : ℂ) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (transform R c).ren i N V γ = adjust (c * scale (tr.a N)) (R.ren i N V γ) := rfl

theorem inverse (c : ℂ) :
    (transform (transform R c) (-c)).ren = R.ren := by
  funext i N
  ext V γ
  rw [coefficients,coefficients,neg_mul,undo]

theorem unchanged_label (c : ℂ) (i N : ℕ) {V : Label} (h : V ∈ Label.dim 11) :
    (transform R c).ren i N V = R.ren i N V := by
  ext γ
  rw [coefficients,below _ (by omega : 11 - 2 * γ.length < 12) (R.ren_dim i N _ V h γ)]

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.price
#print axioms SectorGap.LocalOrder.Quartic.power_drop
#print axioms SectorGap.LocalOrder.Quartic.corrected_bound
#print axioms SectorGap.LocalOrder.Quartic.coefficients
#print axioms SectorGap.LocalOrder.Quartic.inverse
#print axioms SectorGap.LocalOrder.Quartic.unchanged_label
