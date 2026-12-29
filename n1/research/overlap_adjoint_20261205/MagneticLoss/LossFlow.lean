import LossBare
import LossRate

/-!
# The unmarked degrees at every age and the finite measured criterion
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
def areaStage (S : MagneticScales) (i j : FlatSite m) (E : ℝ) {n : ℕ} [NeZero n] (x : Density n) :=
  areaMass x (descendants S i E n) (descendants S j E n)

theorem areaStage.start {n : ℕ} [NeZero n] (u : n = b.side) (i j : FlatSite m) (E : ℝ) :
    areaStage S i j E ((vacuum b).move u.symm) = areaStage S i j E (vacuum b) := by
  subst n
  rfl

theorem Schedule.cone (z : Schedule t σ) (h : TaylorHistory t σ) (odd : Odd σ.L)
    (first : t.side 0 = b.side) (l : ℕ) (hl : l ≤ t.depth) :
    ∀ U, pairCone ((z.flow h first (vacuum b) l hl).v U) := by
  induction l with
  | zero =>
    rw [Schedule.flow]
    suffices ∀ (n : ℕ) (e : b.side = n), ∀ U, pairCone (((vacuum b).move e).v U) from
      this _ first.symm
    intro n e
    subst n
    exact vacuum_cone b
  | succ l ih =>
    rw [Schedule.flow]
    exact pairCone.forward _ _ (z.spin h l hl)
      (fun U => (z.local_layer h odd l hl U).reach) (ih (Nat.le_of_succ_le hl))

def Schedule.ratioPrice (z : Schedule t σ) (l : ℕ) := Real.exp (z.wave l) / σ.L

theorem Schedule.ratio_pos (z : Schedule t σ) (l : ℕ) : 0 < z.ratioPrice l := by
  have e := lt_trans (by decide : 0 < 3) σ.hL
  unfold ratioPrice
  positivity

def Schedule.improved (z : Schedule t σ) (δ : ℕ → ℝ) (l : ℕ) :=
  afterLoss (z.ratioPrice l) (δ l)

theorem Schedule.improved_pos (z : Schedule t σ) (δ : ℕ → ℝ) (l : ℕ) :
    0 < z.improved δ l := mul_pos (z.ratio_pos l) (Real.exp_pos _)

def measuredLoss (z : Schedule t σ) (h : TaylorHistory t σ)
    (b : Micro S) (first : t.side 0 = b.side) (i j : FlatSite m) (A : ℝ) (δ : ℕ → ℝ) :=
  0 ≤ A ∧ (∀ l, l+1 = t.depth → δ l = 0) ∧
  ∀ l, ∀ hl : l < t.depth, 0 ≤ δ l ∧
    (z.draw l hl).covers (z.layer h l hl)
      (z.flow h first (vacuum b) l (Nat.le_of_succ_le hl)) (z.ratioPrice l)
        (descendants S i (reachLeft t A l) (t.side l)) (descendants S j (reachLeft t A l) (t.side l))
        (descendants S i (reachLeft t A (l+1)) (t.side (l+1))) (descendants S j (reachLeft t A (l+1)) (t.side (l+1))) (δ l)

theorem measuredLoss.bound (w : measuredLoss z h b first i j A δ) (odd : Odd σ.L)
    (l : ℕ) (hl : l ≤ t.depth) :
    areaStage S i j (reachLeft t A l) (z.flow h first (vacuum b) l hl) ≤
      (∏ k ∈ range l, z.improved δ k)^2 * areaStage S i j (reachLeft t A 0) (vacuum b) := by
  induction l with
  | zero => rw [Schedule.flow,areaStage.start first,range_zero,prod_empty,one_pow,one_mul]
  | succ l ih =>
    have a := z.cone h odd first l (Nat.le_of_succ_le hl)
    have c := Draw.improve (z.spin h l hl) (z.local_layer h odd l hl)
      (descendants.native S i h w.1 l hl) (descendants.native S j h w.1 l hl) a (w.2.2 l hl).1 (w.2.2 l hl).2
    rw [Schedule.flow,prod_range_succ,mul_comm _ (z.improved δ l),mul_pow,mul_assoc]
    exact c.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hl)) (sq_nonneg _))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.areaStage.start
#print axioms XuGap.MagneticGrid.Centered.Schedule.cone
#print axioms XuGap.MagneticGrid.Centered.Schedule.ratio_pos
#print axioms XuGap.MagneticGrid.Centered.Schedule.improved_pos
#print axioms XuGap.MagneticGrid.Centered.measuredLoss.bound

/-!
# The final held output and its common noise factor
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
def areaAt (S : MagneticScales) (i j : FlatSite m) {n : ℕ} [NeZero n] (a : State n) :=
  areaProbe (descendants S i 0 n) (descendants S j 0 n) a

theorem measuredLoss.held_at (w : measuredLoss z h b first i j A δ) (odd : Odd σ.L)
    (cap : z.endsBelow y) (k : ℕ) (hk : k ≤ t.depth) (positive : 0 < k) (last : k = t.depth)
    (V : Config (t.side k)) :
    let x := z.flow h first (vacuum b) k hk
    pairCone (x.v V) ∧ ∃ c : ℝ, 0 < c ∧
      b.vac.compensated * (fraction y (t.side k)*c) ≤ x.read V ∧
      areaAt S i j (x.v V) ≤
        ((∏ l ∈ range k, z.improved δ l)^2 * areaStage S i j (reachLeft t A 0) (vacuum b))*c := by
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
      have e : z.improved δ k = z.ratioPrice k := by
        simp [Schedule.improved,afterLoss,w.2.1 k last]
      rw [prod_range_succ,e,mul_comm _ (z.ratioPrice k),mul_pow]
      refine u.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (w.bound odd k k₀) (ceiling_pos d.hy _).le)
        (sq_nonneg _)).trans_eq ?_)
      unfold Schedule.ratioPrice
      ring

theorem measuredLoss.held (w : measuredLoss z h b first i j A δ) (odd : Odd σ.L)
    (cap : z.endsBelow y) (positive : 0 < t.depth) {n : ℕ} [NeZero n] (s : t.side t.depth = n)
    (V : Config n) :
    let x := z.result h first s (vacuum b)
    pairCone (x.v V) ∧ ∃ c : ℝ, 0 < c ∧
      b.vac.compensated * (fraction y n*c) ≤ x.read V ∧
      areaAt S i j (x.v V) ≤
        ((∏ l ∈ range t.depth, z.improved δ l)^2 * areaStage S i j (reachLeft t A 0) (vacuum b))*c := by
  subst n
  exact w.held_at odd cap _ le_rfl positive rfl V

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.measuredLoss.held_at
#print axioms XuGap.MagneticGrid.Centered.measuredLoss.held
