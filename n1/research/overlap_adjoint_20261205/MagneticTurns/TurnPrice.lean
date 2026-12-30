import TurnHistory
import TurnRaw

/-!
# The exact signed logarithmic budget in the physical scalar-line units
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}
variable {d : ℕ}
variable {z : Schedule t σ} {first : t.side 0 = b.side} {δ : ℕ → ℝ} {B A : ℝ}
def Schedule.noisePrice (z : Schedule t σ) (b : Micro S) (l : Fin b.N) :=
  z.wave l + Real.log (b.eigenvalue l) + Real.log (z.noiseFactor l)

theorem Schedule.noise_exp (z : Schedule t σ) (L : σ.L = b.L) (l : Fin b.N) :
    z.noiseRate l * ((b.L:ℝ)*b.eigenvalue l) = Real.exp (z.noisePrice b l) := by
  have hL : (b.L:ℝ) ≠ 0 := by unfold Micro.L; positivity
  rw [noisePrice,Real.exp_add,Real.exp_add,Real.exp_log (b.wave l),
    Real.exp_log (z.noiseFactor_pos l),noiseRate,ratioPrice,L]
  field_simp
  ring

theorem Schedule.noise_calibrated (z : Schedule t σ) (L : σ.L = b.L) (B : ℝ) :
    calibrated b (z.noiseRate) B ↔ ∑ l : Fin b.N, z.noisePrice b l ≤ B := by
  constructor
  · rintro ⟨w,q,h,f⟩
    have t := sum_le_sum (s:=univ) fun (l : Fin b.N) _ =>
      Real.exp_le_exp.mp ((z.noise_exp L l).symm.trans_le (h l))
    rw [Fin.sum_univ_eq_sum_range (fun l => w (l+1)-w l + q l),sum_add_distrib,
      sum_range_sub] at t
    exact t.trans f
  intro f
  let q (k : ℕ) := if hk : k < b.N then z.noisePrice b ⟨k,hk⟩ else 0
  have hx (l : Fin b.N) : q l = z.noisePrice b l := dif_pos l.isLt
  refine ⟨fun _ => 0,q,fun l => ?_,?_⟩
  · rw [z.noise_exp L,hx,sub_self,zero_add]
  rw [sub_self,zero_add,←Fin.sum_univ_eq_sum_range q]
  simpa only [hx] using f

theorem Schedule.injected_cost (z : Schedule t σ) (b : Micro S) (l : Fin b.N) :
    z.noisePrice b l ≤ z.wave l + Real.log (b.eigenvalue l) - (1 - z.noiseFactor l) := by
  unfold Schedule.noisePrice
  linarith only [Real.log_le_sub_one_of_pos (z.noiseFactor_pos l)]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.noise_exp
#print axioms XuGap.MagneticGrid.Centered.Schedule.noise_calibrated
#print axioms XuGap.MagneticGrid.Centered.Schedule.injected_cost

/-!
# The exact harmonic price and the sign of the finite-strength remainder
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
variable {y c s : ℝ}

theorem turnExp {u : ℝ} (p : 0 ≤ u) : Real.exp (-u) ≤ 1-u+u^2/2 := by
  have e := Real.sum_le_exp_of_nonneg p 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have q : 0 ≤ 1-u+u^2/2 := by nlinarith [sq_nonneg (u-1)]
  exact le_trans (by nlinarith only [sq_nonneg (u^2)])
    (mul_le_mul_of_nonneg_left e q)

theorem turnLog {v h : ℝ} (w : 0 ≤ v) (z : 0 ≤ h) (q : h ≤ 1) :
    -(8/9*v*h) ≤ Real.log (1-4/9*(2*v-v^2)*h) := by
  have e : Real.exp (-(8/9*v*h)) ≤ 1-4/9*(2*v-v^2)*h := by
    apply (turnExp (by positivity : 0 ≤ 8/9*v*h)).trans
    have l : 0 ≤ v^2*h := by positivity
    linarith only [l,mul_le_mul_of_nonneg_left q l]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le e)).mpr e

theorem turnCos.clip (p : 0 < y) : 1-turnCos y = min 1 (Real.log 2/(8*y)) := by
  unfold turnCos
  have h : 0 < 8*y := by positivity
  split_ifs with k
  · rw [sub_zero,min_eq_left ((one_le_div h).mpr k)]
  rw [sub_sub_cancel,min_eq_right ((div_le_one h).mpr (le_of_not_ge k))]

theorem nativeFactor.form (m : ℕ) (p : Real.log 2 < 8*y) :
    nativeFactor m y = 1 - Real.log 2 / (9*y) * (1-Real.log 2 / (16*y)) * tileShare m ^ 2 := by
  have r := turnCos.circle y
  rw [turnCos,if_neg (not_le.mpr p)] at r
  rw [nativeFactor,tileFactor,show turnSin y ^ 2 = 1 - (1 - Real.log 2 / (8*y))^2 by linarith]
  ring

theorem nativeFactor.harmonic (m : ℕ) [NeZero m] (p : 0 < y) :
    0 ≤ Real.log (nativeFactor m y) + Real.log 2/(9*y) * tileShare m ^ 2 ∧
    Real.log (nativeFactor m y) + Real.log 2/(9*y) * tileShare m ^ 2 ≤
      (Real.log 2)^2/(144*y^2) * tileShare m ^ 2 := by
  have u : 1 ≤ (m:ℝ)^4 := one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ m))
  have l : 0 ≤ tileShare m := sub_nonneg.mpr (inv_le_one_of_one_le₀ u)
  have r : tileShare m ≤ 1 := sub_le_self _ (by positivity)
  have v := turnCos.clip p
  have f : turnSin y ^ 2 = 2*(1-turnCos y)-(1-turnCos y)^2 := by
    linarith only [turnCos.circle y]
  rw [show Real.log 2/(9*y) = 8/9*(Real.log 2/(8*y)) by ring,
      show (Real.log 2)^2/(144*y^2) = 4/9*(Real.log 2/(8*y))^2 by ring]
  constructor
  · have a := turnLog (sub_nonneg.mpr (turnCos.bounds y).2.1.le)
      (sq_nonneg (tileShare m)) (by nlinarith)
    rw [nativeFactor,tileFactor,f]
    have b := mul_le_mul_of_nonneg_right (v.trans_le (min_le_right _ _)) (sq_nonneg (tileShare m))
    linarith only [a,b]
  have le := Real.log_le_sub_one_of_pos (nativeFactor.pos m y)
  apply (add_le_add_right le _).trans
  rw [nativeFactor,tileFactor,f,v]
  have c := mul_nonneg (sq_nonneg (1-Real.log 2/(8*y))) (sq_nonneg (tileShare m))
  rcases le_total 1 (Real.log 2/(8*y)) with a|a
  · rw [min_eq_left a]
    linarith only [c]
  rw [min_eq_right a]
  exact le_of_eq (by ring)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.turnExp
#print axioms XuGap.MagneticGrid.Centered.turnLog
#print axioms XuGap.MagneticGrid.Centered.turnCos.clip
#print axioms XuGap.MagneticGrid.Centered.nativeFactor.form
#print axioms XuGap.MagneticGrid.Centered.nativeFactor.harmonic

/-!
# Uniform summation in reverse cutoff order without changing endpoints
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

theorem turnTail.step (k : ℕ) : 1/((k:ℝ) + 1)^2 ≤ 2 / (k+1:ℝ) - 2 / (k+1+1:ℝ) := by
  have h : 0 < (k:ℝ)+1 := by positivity
  have j : 0 < (k:ℝ)+1+1 := by positivity

  rw [show 2/(k+1:ℝ) - 2/(k+1+1:ℝ) = 2/(((k:ℝ)+1)*(k+1+1:ℝ)) by field_simp; ring]
  rw [div_le_div_iff₀ (pow_pos h 2) (mul_pos h j)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem turnTail.bound (n : ℕ) : ∑ l : Fin n, 1 / ((↑(n-1-l.val):ℝ)+1)^2 ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => 1 / ((↑(n-1-l):ℝ)+1)^2),
    sum_range_reflect (fun j => 1 / ((j:ℝ)+1)^2)]
  let f (l : ℕ) := -(2 / ((l:ℝ)+1))
  have e (k : ℕ) : 1/((k:ℝ)+1)^2 ≤ f (k+1) - f k := by
    simp only [f,Nat.cast_add,Nat.cast_one]
    linarith only [turnTail.step k]
  have t := sum_le_sum (s:=range n) fun k _ => e k
  rw [sum_range_sub] at t
  have v : f n ≤ 0 := neg_nonpos.mpr (by positivity)
  exact t.trans (by rw [show f 0 = -2 by norm_num [f]]; linarith only [v])

theorem turnTail.item {a y x : ℝ} (p : 0 < a) (q : 0 < x) (r : a*x ≤ y) :
    (Real.log 2)^2/(144*y^2) * tileShare m ^ 2 ≤
    ((Real.log 2)^2/(144*a^2) * tileShare m ^ 2) * (1/x^2) := by
  have c := mul_pos p q
  have h := div_le_div_of_nonneg_left (sq_nonneg (Real.log 2))
    (by positivity : 0 < 144*(a*x)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.le r 2) (by norm_num : (0:ℝ) ≤ 144))
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg (tileShare m))).trans
  exact le_of_eq (by ring)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.turnTail.step
#print axioms XuGap.MagneticGrid.Centered.turnTail.bound
#print axioms XuGap.MagneticGrid.Centered.turnTail.item

/-!
# A two-sided signed comparison with the harmonic charge on the very same history
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}
variable {t : PrimaryHistory} {σ : HistoryScale}
variable {p : PatchChoice} {R J r e y : ℝ}
variable {v₀ : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {U : Config S.n} {h : TaylorHistory t σ} {side : t.side t.depth = S.n}
variable {d : ℕ}
variable {z : Schedule t σ} {first : t.side 0 = b.side} {δ : ℕ → ℝ} {B : ℝ}

def Schedule.harmonicPrice (z : Schedule t σ) (b : Micro S) (l : Fin b.N) :=
  z.wave l + Real.log (b.eigenvalue l) -
    if g : 0 < l.val ∧ l.val+1 < t.depth then
      Real.log 2 / (9 * (z.draw (l.val-1)
        (lt_trans (lt_of_le_of_lt (Nat.sub_le l.val 1) (Nat.lt_succ_self l.val)) g.2)).y) *
        tileShare σ.L ^ 2
    else 0

def Schedule.linearStrength (z : Schedule t σ) (b : Micro S) (a : ℝ) :=
  ∀ (l : Fin b.N) (g : 0 < l.val ∧ l.val+1 < t.depth),
    a*((↑(b.N-1-l.val):ℝ)+1) ≤
      (z.draw (l.val-1) (lt_trans (lt_of_le_of_lt (Nat.sub_le l.val 1)
        (Nat.lt_succ_self l.val)) g.2)).y

theorem Schedule.harmonic_step {a : ℝ} (p : 0 < a) (u : z.linearStrength b a)
    (l : Fin b.N) :
    0 ≤ z.noisePrice b l - z.harmonicPrice b l ∧
    z.noisePrice b l - z.harmonicPrice b l ≤
      ((Real.log 2)^2/(144*a^2) * tileShare σ.L ^ 2) * (1/((↑(b.N-1-l.val):ℝ)+1)^2) := by
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  unfold noisePrice noiseFactor harmonicPrice
  split_ifs with g
  · have v := u l g
    have q : 0 < (↑(b.N-1-l.val):ℝ)+1 := by positivity
    obtain ⟨low,high⟩ := nativeFactor.harmonic σ.L ((mul_pos p q).trans_le v)
    have upper := high.trans (turnTail.item p q v)
    exact ⟨by linarith only [low],by linarith only [upper]⟩
  rw [Real.log_one,add_zero,sub_zero,sub_self]
  exact ⟨le_rfl,by positivity⟩

theorem Schedule.harmonic_sum {a : ℝ} (p : 0 < a) (u : z.linearStrength b a) :
    0 ≤ (∑ l : Fin b.N, z.noisePrice b l) - ∑ l : Fin b.N, z.harmonicPrice b l ∧
    (∑ l : Fin b.N, z.noisePrice b l) - (∑ l : Fin b.N, z.harmonicPrice b l) ≤
      (Real.log 2)^2/(72*a^2) * tileShare σ.L ^ 2 := by
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg fun l _ => (harmonic_step p u l).1,?_⟩
  have h := sum_le_sum (s:=univ) fun l _ => (harmonic_step p u l).2
  rw [← Finset.mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (turnTail.bound b.N) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

theorem Schedule.harmonic_calibrated {a : ℝ} (p : 0 < a) (u : z.linearStrength b a)
    (L : σ.L = b.L) (r : ∑ l : Fin b.N, z.harmonicPrice b l ≤ B) :
    calibrated b z.noiseRate (B + (Real.log 2)^2/(72*a^2) * tileShare σ.L ^ 2) := by
  rw [z.noise_calibrated L]
  linarith only [(harmonic_sum p u).2,r]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.harmonic_step
#print axioms XuGap.MagneticGrid.Centered.Schedule.harmonic_sum
#print axioms XuGap.MagneticGrid.Centered.Schedule.harmonic_calibrated
