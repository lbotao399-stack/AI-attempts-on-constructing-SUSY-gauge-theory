import ComparePull

/-!
# Accumulated one-row errors on the magnetic schedule at arbitrary depth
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
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
attribute [local instance] Choices.finite
variable [NeZero m]

def Loss.move (E : Loss n) (e : n = m) : Loss m := e ▸ E

theorem paid.move {E : Loss n} {x y : Density n} {c : ℝ} (p : paid x y c E)
    (e : n = m) : paid (x.move e) (y.move e) c (E.move e) := by
  subst m
  exact p

omit [NeZero m] in
theorem Loss.mono {E F : Loss n} (u : E ≤ F) (e : n = m) : E.move e ≤ F.move e := by
  subst m
  exact u

variable {t : PrimaryHistory} {σ : HistoryScale}

def Schedule.lossAt (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (E : Loss n) : (l : ℕ) → l ≤ t.depth → Loss (t.side l)
  | 0,_ => E.move first.symm
  | i+1,hl => (z.draw i hl).spend (z.layer h i hl)
      (z.lossAt h first E i (Nat.le_of_succ_le hl))

def Schedule.loss (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = n) (side : t.side t.depth = m) (E : Loss n) :=
  (z.lossAt h first E t.depth le_rfl).move side

variable (z : Schedule t σ) (h : TaylorHistory t σ) (first : t.side 0 = n)
    (side : t.side t.depth = m) {E F : Loss n} {x₀ y₀ : Density n} {c : ℝ}

theorem Schedule.paid_at (b : paid x₀ y₀ c E) (l : ℕ) (hl : l ≤ t.depth) :
    paid (z.flow h first x₀ l hl) (z.flow h first y₀ l hl) c (z.lossAt h first E l hl) := by
  induction l with
  | zero =>
    rw [flow,flow,lossAt]
    exact b.move first.symm
  | succ i ih =>
    rw [flow,flow,lossAt]
    exact Draw.spent _ _ (z.spin h i hl) (ih _)

theorem Schedule.paid_end (b : paid x₀ y₀ c E) :
    paid (z.result h first side x₀) (z.result h first side y₀) c (z.loss h first side E) :=
  (z.paid_at h first b t.depth le_rfl).move side

omit [NeZero m] in
theorem Schedule.loss_mono (b : E ≤ F) : z.loss h first side E ≤ z.loss h first side F := by
  apply Loss.mono
  suffices ∀ l, ∀ hl : l ≤ t.depth, z.lossAt h first E l hl ≤ z.lossAt h first F l hl from this _ _
  intro l hl
  induction l with
  | zero =>
    rw [lossAt,lossAt]
    exact Loss.mono b _
  | succ i ih =>
    rw [lossAt,lossAt]
    exact Draw.spend_mono _ _ (ih _)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.paid.move
#print axioms XuGap.MagneticGrid.Centered.Loss.mono
#print axioms XuGap.MagneticGrid.Centered.Schedule.paid_at
#print axioms XuGap.MagneticGrid.Centered.Schedule.paid_end
#print axioms XuGap.MagneticGrid.Centered.Schedule.loss_mono

/-!
# Comparison at the original running mass on every microscopic configuration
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
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}

def sampleProfile (i : FlatSite m) (n : ℕ) [NeZero n] :=
  testAt n (meshCell m (meshPoint i))

def rowCharge (b : Micro S) (p q : RootColor b.side → ℝ) (U : Config b.side)
    (u v : Fields b.side) :=
  10 * (Real.exp (-b.u) * twistedGauge b.β U) *
    changes (plusKet b.side) (fineKet U) (waveField p 0) (waveField q 0) u v

def switchLoss (b : Micro S) (i j : FlatSite m) (C D : ℝ) : Loss b.side :=
  fun p q U =>
    ⨅ u : Fields b.side, ⨅ _ : localized (sampleProfile i b.side) (C*b.mass) u,
    ⨅ v : Fields b.side, ⨅ _ : localized (sampleProfile j b.side) (D*b.mass) v,
    ENNReal.ofReal (rowCharge b p q U u v)

theorem loss_le {u v : Fields b.side}
    (l : localized (sampleProfile i b.side) (C*b.mass) u)
    (r : localized (sampleProfile j b.side) (D*b.mass) v)
    (p q : RootColor b.side → ℝ) (U : Config b.side) :
    switchLoss b i j C D p q U ≤ ENNReal.ofReal (rowCharge b p q U u v) :=
  iInf_le_of_le u (iInf_le_of_le l (iInf_le_of_le v (iInf_le_of_le r le_rfl)))

theorem vacuum_signal (b : Micro S) (p q : RootColor b.side → ℝ) (U : Config b.side) :
    signal p q ((vacuum b).v U) = Real.exp (-b.u) * twistedGauge b.β U *
      response (plusKet b.side) (fineKet U) (waveField p 0) (waveField q 0) := by
  change response _ ((Real.exp (-b.u) : ℂ) • (twistedGauge b.β U:ℂ) • fineKet U) _ _ = _
  simp only [response,createPair,map_smul,inner_smul_right,Complex.re_ofReal_mul,mul_assoc]

theorem original_paid (b : Micro S) (a : 2 < m) (i j : FlatSite m) (C D : ℝ) :
    paid (vacuum b) (mesh b i j) (4*C*D) (switchLoss b i j C D) := by
  intro p q U
  refine le_iInf fun u => le_iInf fun l => le_iInf fun v => le_iInf fun r => ?_
  apply ENNReal.ofReal_le_ofReal
  have u₀ := sources_fine U (fun k => mesh_nonneg a (meshPoint i) (unitSite k))
    (fun k => mesh_nonneg a (meshPoint j) (unitSite k)) l r (waveField p 0) (waveField q 0)
  rw [vacuum_signal,mesh_read b a]
  unfold rowCharge Column.density Micro.meshColumn pieceRead testAt
  refine sub_le_iff_le_add.mpr ((mul_le_mul_of_nonneg_left u₀
    (mul_nonneg (Real.exp_pos _).le (gauge_positive _ _))).trans_eq ?_)
  ring

variable {t : PrimaryHistory} {σ : HistoryScale}
variable (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = b.side) (side : t.side t.depth = S.n)

theorem Schedule.compared (a : 2 < m) (i j : FlatSite m) (C D : ℝ)
    (p q : RootColor S.n → ℝ) (V : Config S.n) :
    ENNReal.ofReal (signal p q ((z.result h first side (vacuum b)).v V) -
      4*C*D*atTerminal (z.bonds.through first side) (b.meshColumn a i j) V) ≤
      z.loss h first side (switchLoss b i j C D) p q V := by
  rw [←z.through_mesh h first side a i j]
  exact z.paid_end h first side (original_paid b a i j C D) p q V

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.loss_le
#print axioms XuGap.MagneticGrid.Centered.vacuum_signal
#print axioms XuGap.MagneticGrid.Centered.original_paid
#print axioms XuGap.MagneticGrid.Centered.Schedule.compared

/-!
# Held comparison at the last normalized draw and both physical cell volumes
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
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}

variable {t : PrimaryHistory} {σ : HistoryScale}
variable (z : Schedule t σ) (h : TaylorHistory t σ)
    (first : t.side 0 = b.side) (side : t.side t.depth = S.n) {η y : ℝ}

theorem Schedule.margin (a : 2 < m) (i j : FlatSite m) (hc : 0 < C) (hd : 0 < D)
    (pp : 0 < η) (p q : RootColor S.n → ℝ) (V : Config S.n)
    (pos : 0 < (z.result h first side (vacuum b)).read V)
    (large : 2*η*(z.result h first side (vacuum b)).read V ≤
      signal p q ((z.result h first side (vacuum b)).v V))
    (small : z.loss h first side (switchLoss b i j C D) p q V ≤
      ENNReal.ofReal (η*(z.result h first side (vacuum b)).read V)) :
    η/(4*C*D) * atTerminal (z.bonds.through first side) b.vac V ≤
      atTerminal (z.bonds.through first side) (b.meshColumn a i j) V := by
  have k := (ENNReal.ofReal_le_ofReal_iff (mul_pos pp pos).le).mp
    ((z.compared h first side a i j C D p q V).trans small)
  rw [←z.through_vacuum h first side,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [k,large]

def comparisonFloor (S : MagneticScales) (m : ℕ) (C D η y : ℝ) :=
  fraction y S.n * (η/(4*C*D)) / cellVolume S m ^ 2

theorem comparison_pos (S : MagneticScales) (m : ℕ) [NeZero m] (y : ℝ)
    (hc : 0 < C) (hd : 0 < D) (pp : 0 < η) : 0 < comparisonFloor S m C D η y :=
  div_pos (mul_pos (fraction_pos y _) (div_pos pp (by positivity))) (pow_pos (cell_mass_pos S m) _)

theorem fraction_mono {x y : ℝ} (g : x ≤ y) (n : ℕ) : fraction y n ≤ fraction x n := by
  unfold fraction
  gcongr

theorem Schedule.return_pair (a : 2 < m) (i j : FlatSite m) (hc : 0 < C) (hd : 0 < D)
    (pp : 0 < η) (cap : z.endsBelow y) (N : t.depth = b.N)
    (good : 0 < b.vac.integral) (parity : Even b.side)
    (p q : RootColor S.n → ℝ) (V : Config S.n)
    (large : 2*η*(z.result h first side (vacuum b)).read V ≤
      signal p q ((z.result h first side (vacuum b)).v V))
    (small : z.loss h first side (switchLoss b i j C D) p q V ≤
      ENNReal.ofReal (η*(z.result h first side (vacuum b)).read V)) :
    comparisonFloor S m C D η y ≤ (b.meshReading i j).re ∧ (b.meshReading i j).im = 0 := by
  obtain ⟨n,P,T,x,hx,le,last⟩ := z.final_step first side (N.symm ▸ b.depth) cap
  have pv : 0 < (z.result h first side (vacuum b)).read V := by
    rw [z.through_vacuum h first side,last]
    exact last_positive hx P T _ good V
  have r := z.margin h first side a i j hc hd pp p q V pv large small
  rw [last] at r
  rw [mesh_physical_read a i j parity,Complex.ofReal_re,Complex.ofReal_im,←mesh_quotient b a]
  refine ⟨div_le_div_of_nonneg_right ?_ (sq_nonneg _),rfl⟩
  exact (mul_le_mul_of_nonneg_right (fraction_mono le _) (by positivity : 0 ≤ η/(4*C*D))).trans
    (last_relative hx P T _ good V (by positivity) r)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.margin
#print axioms XuGap.MagneticGrid.Centered.comparison_pos
#print axioms XuGap.MagneticGrid.Centered.fraction_mono
#print axioms XuGap.MagneticGrid.Centered.Schedule.return_pair
