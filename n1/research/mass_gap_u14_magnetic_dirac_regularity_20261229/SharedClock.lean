import Regularity.CapClock
import Regularity.HistoryCaps
import Regularity.Width

/-!
# One terminal resolution and one onset for the microscopic and the two terminal readings
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory

open XuGap.NativePTransitions947 (Vec)
open XuGap.ActualStationaryHistoryProvider948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.MagneticFock947
variable {S : MagneticScales} {p : PatchChoice} {a b : Vec}
variable {δ c C P : ℝ} {N : ℕ} {Λ Hist : Type*} {r : OriginalHistory Hist}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (t : Micro S) : NeZero t.side := ⟨(micro_side t).ne'⟩


theorem coarser (Y : Boxes S) (i j : ℕ) :
    (S.n:ℝ) ≤ (Y.fixed i j).side := by
  change (S.n:ℝ) ≤ ((S.n * (3^Y.k)^(Y.N j) : ℕ):ℝ)
  exact_mod_cast Nat.le_mul_of_pos_right S.n
    (show 0 < (3^Y.k:ℕ)^(Y.N j) by positivity)

def joint (p : PatchChoice) (r : OriginalHistory Hist) (Λ : Type*) (C D w c : ℝ) (N M : ℕ)
    (Y : Boxes S) (i j : ℕ) (a b : Vec) (δ : ℝ) : Prop :=
  let h := capBox a δ
  let k := capBox b δ
  let V := c*δ^N
  let u := Y.fixed i j
  commonLower h k V ∧ terminalFloor p S.n D w h k V ∧
  historyFloor p r C S.n Λ h k V ∧
  certified u (cap a δ) (cap b δ) (price u p M V)

theorem shared_clock (k : 0 < c) (h : capBound c N) (p : PatchChoice)
    (r : OriginalHistory Hist) (Λ : Type*) (l : 0 ≤ C) (D w : ℝ) :
    ∃ P : ℝ, 0 < P ∧ ∃ M₀ H J : ℕ, 0 < M₀ ∧
    ∀ (S : MagneticScales) (Y : Boxes S) (i j : ℕ), H ≤ periodIndex S.x Y.i → J ≤ j →
    ∀ δ : ℝ, 0 < δ → δ < 1/2 → P < (S.n:ℝ)*δ^(N+2) →
    ∀ a ∈ box, ∀ b ∈ box,
      let M := inverseRadius P δ M₀ N
      M₀ ≤ M ∧ P < (M:ℝ)*δ^N ∧ (M:ℝ)*δ^N ≤ P + M₀ + 2 ∧
        joint p r Λ C D w c N M Y i j a b δ := by
  obtain ⟨P₁,_,H₁,t⟩ := terminal_caps k h p D w
  obtain ⟨P₂,_,H₂,g⟩ := history_caps k h p r l Λ
  obtain ⟨P₃,v,M₀,J,m,f⟩ := moving_response k h p
  let P := max (max P₁ P₂) P₃
  have z : P₃ ≤ P := le_max_right _ _
  have d : 0 < P := v.trans_le z
  refine ⟨P,d,M₀,max H₁ H₂,J,m,?_⟩
  intro S Y i j a₀ b₀ δ q y x a ha b hb
  obtain ⟨x₁,x₂⟩ := max_lt_iff.mp ((max_lt_iff.mp x).1)
  obtain ⟨e,u,o⟩ := width_bounds N M₀ d q (by linarith)
  refine ⟨e,u,o,h a ha b hb δ q y,?_,?_,?_⟩
  · exact t _ _ (le_trans (le_max_left _ _) a₀) _ Y.side δ q y x₁ a ha b hb
  · exact g _ _ (le_trans (le_max_right _ _) a₀) _ Y.side δ q y x₂ a ha b hb
  exact f S Y i j b₀ δ q y ((z.trans_lt x).trans_le
    (mul_le_mul_of_nonneg_right (coarser Y i j) (by positivity))) _ e (z.trans_lt u) a ha b hb

#print axioms XuGap.MagneticGrid.Regularity.coarser
#print axioms XuGap.MagneticGrid.Regularity.joint
#print axioms XuGap.MagneticGrid.Regularity.shared_clock

end XuGap.MagneticGrid.Regularity
