import ScaleBudget
import ConnectedRows

/-!
# Admit the actual side with the original source and scalar units
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Filter Topology
variable {x C r : ℝ} {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (Config)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {a : ℝ}

structure Admitted (p : PatchChoice) (S : MagneticScales) (C a r : ℝ) : Prop where
  large : p.late (connectedPrice p.s C a) (chartPrice p.s) S.n
  size : S.c ≤ p.c
  strict : chartPrice p.s*(S.n:ℝ)⁻¹^2 < min (weak S.x) r

def Admitted.terminal (d : Admitted p S C a r) : Terminal S (3^p.j) where
  s := p.s
  B := totalPrice p.D (connectedPrice p.s C a)
  timed := d.large.1
  small := (mul_le_mul_of_nonneg_left d.size (by norm_num : (0:ℝ) ≤ 192)).trans p.small
  chart := d.size.trans p.chart
  repair := r
  cutoff := d.strict

theorem admitted_eventually (p : PatchChoice) (C a B : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, ((32*3^i:ℕ):ℝ) ≤ B*blockRadius x →
      ∀ S : MagneticScales, S.x = x → S.n = 32*3^i*3^(periodIndex x i) → S.c ≤ p.c →
        Admitted p S C a r ∧
        ∀ w : ℝ, w ≤ unitGrowth x/x →
          (S.n:ℝ)^4*w ≤ 81*Real.exp (-((Real.log (Real.log x))^2)/2) := by
  obtain ⟨N,d⟩ := extra_delay p (connectedPrice p.s C a) (chartPrice p.s)
  filter_upwards [period_delay B N,weak_and_repair (chartPrice p.s) hr,
    eventually_gt_atTop 0] with x h cut hx
  intro i b S sx side c
  have t := h i b
  obtain ⟨large,small⟩ := terminal_side ((Nat.zero_le N).trans_lt t)
  rw [←side] at large small
  refine ⟨⟨?_,c,?_⟩,volume_budget hx small⟩
  · rw [side]
    exact d _ _ t.le
  · rw [sx]
    exact cut _ large

theorem admitted_witness (d : Admitted p S C a r)
    {A : Config S.n} (q : A ∈ patch (center d.terminal) ((S.n:ℝ)⁻¹^4))
    (k : ℕ) (z : ConnectedRows S.n C a) :
    good d.terminal A ∧
    Witness p.s S.c k (3^p.j) A (z.read A) (terminalGraph k A (z.read A)) := by
  have e : A ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4) := q
  exact ⟨terminal_admission _ q,native_witness p.p.le (p.loops _ A e)
    d.large.2.1 (connectedStationary z e d.large.2.2) d.large.1 e S.hc d.terminal.small k⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.admitted_eventually
#print axioms XuGap.MagneticGrid.admitted_witness
