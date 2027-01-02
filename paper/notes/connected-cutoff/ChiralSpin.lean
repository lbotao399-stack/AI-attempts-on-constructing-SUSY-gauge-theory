import ChiralIndex
import StrengthPair

/-! # Two separated gluinos and two strength insertions at index divisible by four

The exact colour sum absorbs the spin rearrangement and the physical
Pauli coefficients. No division by the vacuum is needed.
-/
namespace Paper.Occupied
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+}

private theorem four_sq_zero {z : ℂ} (h : 4 * ‖z‖^2 ≤ 0) : z = 0 := by
  by_contra hz
  exact (not_lt.mpr h) (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hz) 2))

section
variable (cut : Lattice N) (U : GaugeField N) (hu : Regular U)
    {k : ℤ} (hk : latticeIndex cut U = 4*k) (V : GaugeField (N*2))
include hu hk

/-- In equal chirality the sign in the connected identity forces both sides
to vanish. The two-bilinear amplitude alone need not vanish at a zero vacuum. -/
theorem same_chiral_vacuum_zero (s t : Lattice N × Bool) (hd : s.1 ≠ t.1) (he : s.2 = t.2) :
    gluinoIntegral cut U 0 0 * amplitude cut U
      (latticeField s.1 V (.bilinear s.2) * latticeField t.1 V (.bilinear t.2)) = 0 := by
  have h := physical_chiral_squares cut U hu V s t hd
  rw [single_chiral_zero cut U hu hk V s, zero_mul, zero_sub, if_pos he, mul_one] at h
  refine le_antisymm (neg_nonneg.mp ?_)
    (mul_nonneg (gluino_nonneg cut U hu) (double_chiral_nonneg cut U hu V s t hd))
  rw [h]
  exact mul_nonneg (by norm_num) (Complex.zero_le_real.mpr (by positivity))

theorem physical_spin_index_bound (p q : Component N) (hd : p.1 ≠ q.1) :
    4 * ‖amplitude cut U (gen p * gen q)‖^2 ≤
      ‖gluinoIntegral cut U 0 0‖ * ‖amplitude cut U
        (latticeField p.1 V (.bilinear (spinColour p).1.2) *
          latticeField q.1 V (.bilinear (spinColour q).1.2))‖ := by
  refine le_trans ?_ (physical_index_squares cut U hu hk V
    (spinColour p).1 (spinColour q).1 hd).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (physical_spin_sq cut U hu p q hd).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => ?_) (Finset.mem_univ (spinColour p).2))
  · exact Finset.single_le_sum (f := fun b =>
      ‖amplitude cut U (gen (colourLeft (spinColour p)) * gen (colourLeft ((spinColour q).1,b)))‖^2 +
      ‖amplitude cut U (gen (colourLeft (spinColour p)) * gen (colourRight ((spinColour q).1,b)))‖^2)
        (fun b _ => by positivity) (Finset.mem_univ (spinColour q).2)
  · positivity

theorem physical_spin_same_zero (p q : Component N) (hd : p.1 ≠ q.1)
    (he : (spinColour p).1.2 = (spinColour q).1.2) :
    amplitude cut U (gen p * gen q) = 0 := by
  have h := physical_spin_index_bound cut U hu hk (trivialField (N*2)) p q hd
  have hz := same_chiral_vacuum_zero cut U hu hk (trivialField (N*2))
    (p.1,(spinColour p).1.2) (q.1,(spinColour q).1.2) hd he
  dsimp only at hz
  rw [← norm_mul,hz,norm_zero] at h
  exact four_sq_zero h

theorem physical_spin_vacuum_zero (p q : Component N) (hd : p.1 ≠ q.1)
    (hz : gluinoIntegral cut U 0 0 = 0) : amplitude cut U (gen p * gen q) = 0 := by
  have h := physical_spin_index_bound cut U hu hk (trivialField (N*2)) p q hd
  rw [hz,norm_zero,zero_mul] at h
  exact four_sq_zero h
end

section
variable (cut : Lattice N) (V : GaugeField (N*2)) (hu : Regular (fermionLinks V))
    {k : ℤ} (hk : latticeIndex cut (fermionLinks V) = 4*k)
    (x y : Lattice N) (ρ σ α τ υ β : Fin 4)
include hu hk

theorem physical_strength_index_bound (hd : x ≠ y) :
    4 * ‖amplitude cut (fermionLinks V)
      (latticeField x V (.strength ρ σ α) * latticeField y V (.strength τ υ β))‖^2 ≤
      ‖gluinoIntegral cut (fermionLinks V) 0 0‖ *
        ‖amplitude cut (fermionLinks V)
          (latticeField x V (.bilinear (decide (α.val < 2))) *
           latticeField y V (.bilinear (decide (β.val < 2))))‖ := by
  refine le_trans ?_ (physical_index_squares cut (fermionLinks V) hu hk V
    (x,decide (α.val < 2)) (y,decide (β.val < 2)) hd).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (physical_strength_contract cut V x y ρ σ α τ υ β).trans ?_
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    physical_spin_sq cut (fermionLinks V) hu (x,α,i) (y,β,j) hd

theorem physical_strength_same_zero (hd : x ≠ y)
    (he : decide (α.val < 2) = decide (β.val < 2)) :
    amplitude cut (fermionLinks V)
      (latticeField x V (.strength ρ σ α) * latticeField y V (.strength τ υ β)) = 0 := by
  have h := physical_strength_index_bound cut V hu hk x y ρ σ α τ υ β hd
  have hz := same_chiral_vacuum_zero cut (fermionLinks V) hu hk V
    (x,decide (α.val < 2)) (y,decide (β.val < 2)) hd he
  dsimp only at hz
  rw [← norm_mul,hz,norm_zero] at h
  exact four_sq_zero h

theorem physical_strength_vacuum_zero (hd : x ≠ y) (hz : gluinoIntegral cut (fermionLinks V) 0 0 = 0) :
    amplitude cut (fermionLinks V)
      (latticeField x V (.strength ρ σ α) * latticeField y V (.strength τ υ β)) = 0 := by
  have h := physical_strength_index_bound cut V hu hk x y ρ σ α τ υ β hd
  rw [hz,norm_zero,zero_mul] at h
  exact four_sq_zero h
end

end
end Paper.Occupied
