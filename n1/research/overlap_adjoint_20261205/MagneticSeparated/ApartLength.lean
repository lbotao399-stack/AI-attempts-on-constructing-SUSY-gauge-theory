import ApartReach

/-!
# A single spare length moment suffices after counting all interaction choices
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
variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ} {A : ℝ}
variable {i j : ℕ}

variable {d L k s : ℕ} {l : Fin 4 → RootColor n}
variable {M : ℝ} {r : ℂ}

theorem joined_rows (h : TaylorHistory t σ) (a : 0 ≤ A)
    {l : Fin 4 → RootColor (t.side t.depth)}
    (p : i ≤ t.depth) (u v : Fin 4) (q : u ≠ v)
    {R T : Matrix (Slot (t.side t.depth)) (Slot (t.side i)) ℂ}
    (b : downstream t A i R) (c : downstream t A i T)
    {x y : Site (t.side i)}
    (r : actColumn Rᴴ (fieldUnit (l u) 0) x ≠ 0)
    (w : actColumn Tᴴ (fieldUnit (l v) 0) y ≠ 0) (f : chainCost x y s) :
    meeting l A σ.L (t.depth-i) s :=
  ⟨_,side_from_end h p,u,v,q,x,y,b.support h a _ _ r,c.support h a _ _ w,f⟩

def byLength (l : Fin 4 → RootColor n) (A : ℝ) (L k : ℕ) (M : ℝ) (r : ℂ) :=
  ∃ P : ℕ, ∃ v : ℕ → ℂ, HasSum v r ∧
    (∀ s, v s ≠ 0 → meeting l A L k s) ∧
    ∀ F : Finset ℕ, ∑ s ∈ F, (s:ℝ)^(P+1)*‖v s‖ ≤ M*((L:ℝ)^k)^P

theorem byLength.bound [NeZero n] (p : distributed d l) (window : 2*(2+3*A)+1 ≤ (d:ℝ))
    (b : 0 < L) (v : byLength l A L k M r) :
    ‖r‖ ≤ M * ((L:ℝ)⁻¹)^k := by
  obtain ⟨P,v,w,h,f⟩ := v
  have a : 0 < (L:ℝ)^k := by positivity
  apply le_of_tendsto w.norm
  refine Eventually.of_forall fun F => (norm_sum_le _ _).trans ?_
  have q : ((L:ℝ)^k)^(P+1) * (∑ s ∈ F, ‖v s‖) ≤ M*((L:ℝ)^k)^P := by
    rw [Finset.mul_sum]
    refine le_trans (sum_le_sum fun s _ => ?_) (f F)
    by_cases t : v s = 0
    · simp [t]
    have le := (h s t).long p window b
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.le (by exact_mod_cast le.le) _)
      (norm_nonneg _)
  rw [pow_succ,mul_assoc,mul_comm M] at q
  have g := le_of_mul_le_mul_left q (pow_pos a P)
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ a,mul_comm]
  exact g

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.joined_rows
#print axioms XuGap.MagneticGrid.Centered.byLength.bound

/-!
# Summing the price of the first connection above a fixed level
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
variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ} {A : ℝ}
variable {i j : ℕ}

variable {r M : ℝ} {u N k d L : ℕ} {l : Fin 4 → RootColor n}

theorem geometric_error (r : ℝ) (hr : 0 ≤ r) (lt : r < 1) (M : ℝ) (m : 0 ≤ M)
    (f : ℕ → ℂ) (step : ∀ k, u ≤ k → k < N → ‖f (k+1)-f k‖ ≤ M*r^k) (cut : u ≤ N) :
    ‖f N-f u‖ ≤ M/(1-r)*r^u := by
  have t : ‖f N-f u‖ ≤ M/(1-r)*r^u - M/(1-r)*r^N := by
    induction cut with
    | refl => simp
    | @step i hi ih =>
      have g := ih (fun k g hk => step k g (Nat.lt_succ_of_lt hk))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f i) _).trans
        ((add_le_add (step i hi (Nat.lt_succ_self _)) g).trans_eq ?_)
      rw [pow_succ]
      have y : 1-r ≠ 0 := (sub_pos.mpr lt).ne'
      field_simp
      ring
  exact t.trans (sub_le_self _ (mul_nonneg (div_nonneg m (sub_nonneg.mpr lt.le)) (pow_nonneg hr _)))

theorem inverse_lt {L : ℕ} (p : 1 < L) : (L:ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast p)

theorem tail_bound [NeZero n] (a : distributed d l) (window : 2*(2+3*A)+1 ≤ (d:ℝ))
    (b : 1 < L) (m : 0 ≤ M) (f : ℕ → ℂ)
    (step : ∀ k, u ≤ k → k < N → byLength l A L k M (f (k+1)-f k)) (cut : u ≤ N) :
    ‖f N-f u‖ ≤ M/(1-(L:ℝ)⁻¹)*((L:ℝ)⁻¹)^u :=
  geometric_error _ (by positivity) (inverse_lt b) M m f
    (fun k h p => (step k h p).bound a window (Nat.zero_lt_of_lt b)) cut

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.geometric_error
#print axioms XuGap.MagneticGrid.Centered.inverse_lt
#print axioms XuGap.MagneticGrid.Centered.tail_bound
