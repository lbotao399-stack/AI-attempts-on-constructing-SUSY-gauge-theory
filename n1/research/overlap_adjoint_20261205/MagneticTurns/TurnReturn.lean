import TurnHistory
import TurnPrice

/-!
# The final held output after every strict interior factor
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
theorem noiseInputs.held_at (w : noiseInputs z i j S A)
    (h : TaylorHistory t σ) (first : t.side 0 = b.side) (odd : Odd σ.L)
    (cap : z.endsBelow y) (k : ℕ) (hk : k ≤ t.depth) (positive : 0 < k) (last : k = t.depth)
    (V : Config (t.side k)) :
    let x := z.flow h first (vacuum b) k hk
    pairCone (x.v V) ∧ ∃ c : ℝ, 0 < c ∧
      b.vac.compensated * (fraction y (t.side k)*c) ≤ x.read V ∧
      areaAt S i j (x.v V) ≤
        ((∏ l ∈ range k, z.noiseRate l)^2 * areaStage S i j (reachLeft t A 0) (vacuum b))*c := by
  cases k with
  | zero => exact (lt_irrefl _ positive).elim
  | succ k =>
    let d := z.draw k hk
    let l := z.layer h k hk
    let k₀ := Nat.le_of_succ_le hk
    let a := z.flow h first (vacuum b) k k₀
    refine ⟨z.cone h odd first _ hk V,ceiling d.y (t.side (k+1)),ceiling_pos d.hy _,?_,?_⟩
    · have h₁ : ∀ U, 0 ≤ (vacuum b).read U := fun U => by
        rw [vacuum_read]
        exact mul_nonneg (Real.exp_pos _).le (density_nonneg _ _)
      have g := chain_integral (z.bonds.chain first k k₀) _ (vacuum b).read_meas (vacuum b).read_int
      have g' := d.P.held d.hy g.2.1 (chain_positive _ _ h₁) V
      have e : (∫ U, (vacuum b).read U ∂linkMeasure b.side) = b.vac.compensated := by
        simp_rw [vacuum_read]
        rw [integral_const_mul]; rfl
      rw [g.2.2,e] at g'
      change _ ≤ (d.forward l a).read V
      rw [d.read,show a.read = _ from z.read_at h first (vacuum b) k k₀]
      have pos : 0 ≤ b.vac.compensated := mul_nonneg (Real.exp_pos _).le
        (integral_nonneg (density_nonneg _))
      exact le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (fraction_mono (cap k hk last) _) (ceiling_pos d.hy _).le)
        pos) g'.1
    · have p := z.cone h odd first k k₀
      have u := d.area_upper (z.spin h k hk) (z.local_layer h odd k hk)
        (descendants.native S i h w.1 k hk) (descendants.native S j h w.1 k hk) p V
      rw [show reachLeft t A (k+1) = 0 from last.symm ▸ reachLeft.endpt t A] at u
      have e : z.noiseRate k = z.ratioPrice k := by
        simp [Schedule.noiseRate,Schedule.noiseFactor,last]
      rw [prod_range_succ,e,mul_comm _ (z.ratioPrice k),mul_pow]
      refine u.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (w.bound h first odd k k₀) (ceiling_pos d.hy _).le)
        (sq_nonneg _)).trans_eq ?_)
      unfold Schedule.ratioPrice
      ring

theorem noiseInputs.held (w : noiseInputs z i j S A)
    (h : TaylorHistory t σ) (first : t.side 0 = b.side) (odd : Odd σ.L)
    (cap : z.endsBelow y) (positive : 0 < t.depth) {n : ℕ} [NeZero n] (s : t.side t.depth = n)
    (V : Config n) :
    let x := z.result h first s (vacuum b)
    pairCone (x.v V) ∧ ∃ c : ℝ, 0 < c ∧
      b.vac.compensated * (fraction y n*c) ≤ x.read V ∧
      areaAt S i j (x.v V) ≤
        ((∏ l ∈ range t.depth, z.noiseRate l)^2 * areaStage S i j (reachLeft t A 0) (vacuum b))*c := by
  subst n
  exact w.held_at h first odd cap _ le_rfl positive rfl V

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.noiseInputs.held_at
#print axioms XuGap.MagneticGrid.Centered.noiseInputs.held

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
variable {q : U ∈ patch (center v₀.terminal) ((S.n:ℝ)⁻¹^4)}

theorem noiseInputs.return_pair (g : StableMesh (σ:=σ) v₀ a i j) (budget : 3 ≤ J)
    (w : noiseInputs z i j S A)
    (price : calibrated b (z.noiseRate) B)
    (c : unmarkedAt h side v₀ q ((z.result h first side (vacuum b)).v U))
    (cap : z.endsBelow y) (N : t.depth = b.N) (L : σ.L = b.L)
    (good : 0 < b.vac.integral) (parity : Even b.side) :
    comparisonFloor S m (paidConstant S m B) (paidConstant S m B) 8 y <
      (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  have odd : Odd σ.L := by rw [L,Micro.L]; exact (by decide : Odd 3).pow
  obtain ⟨p,c₀,hc,hZ,hQ⟩ := w.held h first odd cap (N.symm ▸ b.depth) side U
  have sig := c.area g budget p
  have a₀ : 0 < b.vac.compensated := mul_pos (Real.exp_pos _) good
  have q₀ : 0 ≤ areaStage S i j (reachLeft t A 0) (vacuum b) := areaMass.positive _ _ (vacuum_cone b)
  have r : ∏ l ∈ range t.depth, z.noiseRate l ≤ coefficient S B*b.mass := by
    rw [N]
    exact price.mass fun l _ => (z.noiseRate_pos l).le
  rw [mesh_physical_read a i j parity,Complex.ofReal_re,Complex.ofReal_im,←mesh_quotient b a]
  refine ⟨div_lt_div_of_pos_right ?_ (pow_pos (cell_mass_pos S m) 2),rfl⟩
  exact cancel_held a₀ hc (paidConstant_pos S m B) (half_pos (inside_pos m))
    q₀ (prod_nonneg fun l _ => (z.noiseRate_pos l).le) r (area_start b a i j (w.2.2.2.1.mono (reachLeft.bound t A w.1 0 side))) hZ hQ sig rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.noiseInputs.return_pair
