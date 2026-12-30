import LossFlow

/-!
# Cancel the final density and return to the physical integrated magnetic pair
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
theorem cancel_held {Z P M F Q A Y W c C D b : ℝ} (hz : 0 < Z) (hc : 0 < c) (hd : 0 < D)
    (hb : 0 < b) (hq : 0 ≤ Q) (hp : 0 ≤ P)
    (cost : P ≤ C*M) (bare : (b*M)^2 * Q ≤ 4*A)
    (start : Z * (F*c) ≤ Y) (fin : W ≤ (P^2 * Q)*c)
    (sig : 8*Y < W) (defD : D = C/b) :
    F * (8/(4*D*D)) < A/Z := by
  have a : 8*Z*F < P^2*Q := by
    refine (mul_lt_mul_iff_of_pos_right hc).mp ?_
    rw [mul_assoc (8*Z),mul_assoc]
    exact (mul_le_mul_of_nonneg_left start (by norm_num : (0:ℝ) ≤ 8)).trans_lt (sig.trans_le fin)
  have h₁ := a.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp cost 2) hq)
  have t : D*b = C := by rw [defD,div_mul_cancel₀ _ hb.ne']
  rw [←t, mul_assoc D, mul_pow, mul_assoc (D^2)] at h₁
  have u := h₁.trans_le (mul_le_mul_of_nonneg_left bare (sq_nonneg _))
  rw [lt_div_iff₀ hz,←mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [u]

variable {q : U ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)}

theorem unmarkedAt.area {x : State S.n} (g : StableMesh (σ:=σ) v₀ a i j)
    (budget : 3 ≤ J) (c : unmarkedAt h side v₀ q x) (p : pairCone x) :
    8 * (⟪plusKet S.n,x⟫_ℂ).re < areaAt S i j x := by
  obtain ⟨k,l,hk,hl,hi⟩ := c.lines g budget
  have w : 4 * signal (pointRow k) (pointRow l) x ≤ areaAt S i j x :=
    area_lower (i:=k) (j:=l) p (descendants.meet S i hk) (descendants.meet S j hl)
  linarith only [hi,w]

theorem measuredLoss.return_pair (g : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (safe : interiorSafe m ((2+3*A)/(S.n:ℝ))) (w : measuredLoss z h b first i j A δ)
    (price : calibrated b (z.improved δ) B)
    (c : unmarkedAt h side v₀ q ((z.result h first side (vacuum b)).v U))
    (cap : z.endsBelow y) (N : t.depth = b.N) (L : σ.L = b.L)
    (good : 0 < b.vac.integral) (parity : Even b.side) :
    comparisonFloor S m (paidConstant S m B) (paidConstant S m B) 8 y <
      (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  have odd : Odd σ.L := by rw [L,Micro.L]; exact (by decide : Odd 3).pow
  obtain ⟨p,c₀,hc,hZ,hQ⟩ := w.held odd cap (N.symm ▸ b.depth) side U
  have sig := c.area g budget p
  have a₀ : 0 < b.vac.compensated := mul_pos (Real.exp_pos _) good
  have q₀ : 0 ≤ areaStage S i j (reachLeft t A 0) (vacuum b) := areaMass.positive _ _ (vacuum_cone b)
  have r : ∏ l ∈ range t.depth, z.improved δ l ≤ coefficient S B*b.mass := by
    rw [N]
    exact price.mass fun l _ => (z.improved_pos δ l).le
  rw [mesh_physical_read a i j parity,Complex.ofReal_re,Complex.ofReal_im,←mesh_quotient b a]
  refine ⟨div_lt_div_of_pos_right ?_ (pow_pos (cell_mass_pos S m) 2),rfl⟩
  exact cancel_held a₀ hc (paidConstant_pos S m B) (half_pos (inside_pos m))
    q₀ (prod_nonneg fun l _ => (z.improved_pos δ l).le) r (area_start b a i j (safe.mono (reachLeft.bound t A w.1 0 side))) hZ hQ sig rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.cancel_held
#print axioms XuGap.MagneticGrid.Centered.unmarkedAt.area
#print axioms XuGap.MagneticGrid.Centered.measuredLoss.return_pair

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
def Schedule.fittedLoss (z : Schedule t σ) (b : Micro S) (δ : ℕ → ℝ) (l : Fin b.N) :=
  z.wave l + Real.log (b.eigenvalue l) - Real.log (1+δ l)/2

theorem Schedule.fitted_exp (z : Schedule t σ) (L : σ.L = b.L) (δ : ℕ → ℝ) (l : Fin b.N) :
    z.improved δ l * ((b.L:ℝ)*b.eigenvalue l) = Real.exp (z.fittedLoss b δ l) := by
  have hL : (b.L:ℝ) ≠ 0 := by unfold Micro.L; positivity
  rw [fittedLoss,sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log (b.wave l),
    improved,afterLoss,ratioPrice,L,neg_div]
  field_simp
  ring

theorem Schedule.calibrated_iff (z : Schedule t σ) (L : σ.L = b.L) (δ : ℕ → ℝ) (B : ℝ) :
    calibrated b (z.improved δ) B ↔ ∑ l : Fin b.N, z.fittedLoss b δ l ≤ B := by
  constructor
  · rintro ⟨w,q,h,f⟩
    have t := sum_le_sum (s:=univ) fun (l : Fin b.N) _ =>
      Real.exp_le_exp.mp ((z.fitted_exp L δ l).symm.trans_le (h l))
    rw [Fin.sum_univ_eq_sum_range (fun l => w (l+1)-w l + q l),sum_add_distrib,
      sum_range_sub] at t
    exact t.trans f
  intro f
  let q (k : ℕ) := if hk : k < b.N then z.fittedLoss b δ ⟨k,hk⟩ else 0
  have hx (l : Fin b.N) : q l = z.fittedLoss b δ l := dif_pos l.isLt
  refine ⟨fun _ => 0,q,fun l => ?_,?_⟩
  · rw [z.fitted_exp L,hx,sub_self,zero_add]
  rw [sub_self,zero_add,←Fin.sum_univ_eq_sum_range q]
  simpa only [hx] using f

theorem Schedule.fitted_bound (z : Schedule t σ) (b : Micro S) (δ : ℕ → ℝ)
    (nonneg : ∀ l : Fin b.N, 0 ≤ δ l) :
    (∑ l : Fin b.N, z.fittedLoss b δ l) ≤
      ∑ l : Fin b.N, (z.wave l + Real.log (b.eigenvalue l) - δ l/2 + δ l^2/2) := by
  refine sum_le_sum fun l _ => ?_
  unfold fittedLoss
  linarith only [save_log (nonneg l)]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.fitted_exp
#print axioms XuGap.MagneticGrid.Centered.Schedule.calibrated_iff
#print axioms XuGap.MagneticGrid.Centered.Schedule.fitted_bound
