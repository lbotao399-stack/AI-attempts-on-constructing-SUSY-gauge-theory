import ExactContacts.FrameNorm

/-!
# A complex link disc with a uniform slack margin
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame)
variable (W : WilsonFrame (Slot n))

def Usable (r : ℝ) : Prop := 0 < r ∧ r ≤ 1/4 ∧
    ∀ u : SU2, ‖1-fundamental u‖ < r → ∀ z : ℂ, ‖z‖ ≤ 2 →
    denom u z ≠ 0 ∧ ‖colour u z - 1‖ < 1/4096 ∧ ‖(colour u z)ᵀ - 1‖ < 1/4096

theorem usable_radius : ∃ R : ℝ, 0 < R ∧ ∀ r, 0 < r → r ≤ R → Usable r := by
  obtain ⟨s,p,h⟩ := safe (δ:=1/4096) (by norm_num)
  exact ⟨min s (1/4),lt_min p (by norm_num),fun _ a b => ⟨a,(le_min_iff.mp b).2,
    fun u t => h u (t.trans_le (le_min_iff.mp b).1)⟩⟩

theorem Usable.real (p : Usable r) (a : U ∈ patch 1 r) (h : t ∈ Icc (1/4:ℝ) 1) (l : Link n) :
    0 < scale (U l) t := scale_positive h ((patch_unit a l).le.trans p.2.1)

theorem Usable.nonzero (p : Usable r) (a : U ∈ patch 1 r) (h : ‖z‖ < 2) (l : Link n) :
    denom (U l) z ≠ 0 := (p.2.2 _ (patch_unit a l) z h.le).1

theorem Usable.small (p : Usable r) (a : U ∈ patch 1 r) (h : ‖z‖ < 2) (b : Bool) (μ : Fin 4) :
    ‖rotate b U μ z - 1‖ ≤ 1/4096 := by
  apply assemble_bound (by norm_num)
  intro x
  have e := (p.2.2 _ (patch_unit a (x,μ)) z h.le).2
  cases b
  · exact e.1.le
  exact e.2.le

variable [NeZero n]

theorem h_change (p : Usable r) (a : U ∈ patch 1 r) (h : ‖z‖ < 2) :
    ‖hamiltonian W U z - W.H‖ ≤ 1/512 := by
  rw [hamiltonian,WilsonFrame.H,WilsonFrame.H0,←mul_sub,add_sub_add_left_eq_sub,
    ←Finset.sum_sub_distrib]
  refine (norm_mul_le_of_le (frame_chir W).le (norm_sum_le_of_le _
    (n:=fun _ => (2:ℝ)*(1/4096)) ?_)).trans (by norm_num)
  intro μ _
  apply addend_change
  · have s := norm_mul_le_of_le (p.small a h false μ) (W.shift_norm μ).le
    rwa [sub_mul,one_mul,mul_one] at s
  have s := norm_mul_le_of_le (show ‖star (W.T μ)‖ ≤ 1 by rw [norm_star,W.shift_norm])
    (p.small a h true μ)
  rwa [mul_sub,mul_one,one_mul] at s

end ExactContacts.Radial
