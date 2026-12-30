import WilsonPatch.Stability

/-!
# Comparing arbitrary configurations and stationary corrections at the same width
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}

variable {u v : Fields n} {t : ℝ} {F G : Op n}

structure Match (t : ℝ) (F G : Op n) : Prop where
  compare : ∀ u v, Frame (missing F) u v →
    ∃ z w, Frame (missing G) z w ∧ Close t z u ∧ Close t w v ∧
      ∀ f g : Site n → ℝ, unitTest f → unitTest g →
        ‖read f g z w - read f g u v‖ ≤ 24*t

variable [NeZero n] {A : Config n} {B : ℝ} {d : Band A B} {Z : Reading d m}

variable {U : Config n} {C : ℝ} {e : Band U C} {s : Selection} {K : ℕ}

def spread (s : Selection) (B C : ℝ) :=
  (|2*B+s.D|+|2*C+s.D|)*192 / s.ε

theorem spread_nonneg (s : Selection) (B C : ℝ) : 0 ≤ spread s B C := by
  have h := s.shift.1
  unfold spread
  positivity

theorem residual (d : Band A B) (e : Band U C)
    (same : d.width = e.width)
    (a : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (b : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (h : u ∈ missing d.F) (p : ‖u‖ = 1) :
    ‖bandDirac e.F u‖ ≤ s.ε/(192*n) * (spread s B C / n) := by
  have x := band_moved d s.hD.le s.words a u
  have y := band_moved e s.hD.le s.words b u
  rw [p,mul_one,same,kills_missing (band_graph d).1 _ h,zero_sub,norm_neg] at x
  rw [p,mul_one] at y
  have j := s.shift.1
  have l := NeZero.pos n
  have t := norm_sub_le_norm_sub_add_norm_sub (bandDirac e.F u)
    (word e.width (seam (reference s.ε n)) (asSite u)) 0
  rw [sub_zero,sub_zero] at t
  refine t.trans ((add_le_add y x).trans_eq ?_)
  unfold spread
  field_simp
  ring

theorem matching (d : Band A B) (e : Band U C)
    (same : d.width = e.width)
    (a : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (b : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (g : ready s C n K) (small : 7*(spread s B C / n) < 1) :
    Match (14*(spread s B C / n)) d.F e.F := by
  constructor
  intro u v p
  obtain ⟨z,w,f,i,j⟩ := frame_lift g e b p
    (residual d e same a b p.left p.first) (residual d e same a b p.right p.second) small
  have x : Close (14*(spread s B C / n)) z u := ⟨f.first,p.first,i⟩
  have y : Close (14*(spread s B C / n)) w v := ⟨f.second,p.second,j⟩
  exact ⟨z,w,f,x,y,fun _ _ l r => read_close l r x y f.left.2 f.right.2 p.left.2 p.right.2⟩

theorem comparison_after (s : Selection) (B C : ℝ) {η : ℝ} (h : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      7*(spread s B C / n) < 1 ∧ 24*(14*(spread s B C / n)) < η := by
  obtain ⟨L,d⟩ := exists_nat_gt (7*spread s B C)
  obtain ⟨M,f⟩ := exists_nat_gt (336*spread s B C / η)
  refine ⟨max L M,fun n hn => ?_⟩
  have a : 7*spread s B C < (n:ℝ) := d.trans_le (Nat.cast_le.mpr (by omega))
  have b : 336*spread s B C / η < (n:ℝ) := f.trans_le (Nat.cast_le.mpr (by omega))
  have p := (mul_nonneg (by norm_num : (0:ℝ) ≤ 7) (spread_nonneg s B C)).trans_lt a
  rw [div_lt_iff₀ h] at b
  constructor
  · rw [←mul_div_assoc,div_lt_iff₀ p,one_mul]
    exact a
  rw [←mul_div_assoc,←mul_div_assoc,div_lt_iff₀ p]
  linarith only [b]

#print axioms XuGap.MagneticGrid.WilsonPatch.Match
#print axioms XuGap.MagneticGrid.WilsonPatch.spread
#print axioms XuGap.MagneticGrid.WilsonPatch.spread_nonneg
#print axioms XuGap.MagneticGrid.WilsonPatch.residual
#print axioms XuGap.MagneticGrid.WilsonPatch.matching
#print axioms XuGap.MagneticGrid.WilsonPatch.comparison_after

end XuGap.MagneticGrid.WilsonPatch
