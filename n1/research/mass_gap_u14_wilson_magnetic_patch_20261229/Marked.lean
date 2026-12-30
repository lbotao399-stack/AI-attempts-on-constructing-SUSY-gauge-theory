import WilsonPatch.Index

/-!
# Positive bare double reading and zero Pfaffian on the very same configurations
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
variable [NeZero n] {A : Config n} {B : ℝ} {d : Band A B} {Z : Reading d m}
open XuGap.ActualFiniteSU2OverlapU01 (charge pfaffianOrdered orderedMatrix slotCount polarity slack)
open scoped Matrix.L2OpNorm
variable {β : ℝ} {p : PatchChoice}

theorem vacuum_norm_read (A : Config n) : ‖⟪plusKet n,fineKet A⟫_ℂ‖ = emptyRead A := by
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨_,y,f⟩ := fine_choice A
  have b := vacuum_sign a y
  rw [emptyRead,e,f]
  exact signed_norm b.1 b.2.2

theorem zero_pf (e : Even n) (h : twistedGauge β A ≠ 0) (z : emptyRead A = 0) :
    pfaffianOrdered (slotCount n) (orderedMatrix (charge * magneticOverlap A)) = 0 := by
  rw [←periodic_pfaffian e h,←norm_eq_zero,vacuum_norm_read,z]

theorem fine_order (h : twistedGauge β A ≠ 0)
    (g : ready p.s (fineCost*p.D) n (3^p.j))
    (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4)) :
    let d := fineBand h p.p.le (p.loops n A q)
    ∃ m, ∃ Z : Reading d m, Nonempty (Ordered Z) ∧ m + 4 = 6*n^4 ∧
      ∃ b : ℝ, 1/32 ≤ b ∧ determinantFloor p n ≤ Z.D.det.re ∧
        ∀ r, doubleRead (3^p.j) r A = r^2*(Z.D.det.re*b) := by
  let u := fineBand h p.p.le (p.loops n A q)
  have v := native_pair p.s g u q
  obtain ⟨m,Z,⟨o⟩⟩ := reading_exists u v.2.2.2.1 (fine_transport A)
  exact ⟨m,Z,⟨o⟩,(congrArg (fun x => x+4) (reading_size u Z).symm).trans v.2.1,
    bare_factorization p g q o rfl rfl⟩

def signal (p : PatchChoice) (r : ℝ) (n : ℕ) :=
  r^2 * (determinantFloor p n * (1/32))

theorem signal_pos (p : PatchChoice) {r : ℝ} (h : 0 < r) (n : ℕ) [NeZero n] :
    0 < signal p r n := mul_pos (by positivity) (mul_pos (det_pos p n) (by norm_num))

theorem marked_point (e : Even n) (h : twistedGauge β A ≠ 0)
    (g : ready p.s (fineCost*p.D) n (3^p.j))
    (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4)) :
    Index p A ∧ (∀ r, signal p r n ≤ doubleRead (3^p.j) r A) ∧
      emptyRead A = 0 ∧
      pfaffianOrdered (slotCount n) (orderedMatrix (charge * magneticOverlap A)) = 0 := by
  obtain ⟨m,Z,_,_,b,a,d,f⟩ := fine_order h g q
  have t (r : ℝ) : signal p r n ≤ doubleRead (3^p.j) r A := by
    rw [f]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul d a (by norm_num) ((det_pos p n).le.trans d)) (sq_nonneg _)
  have z := (fine_support (3^p.j) 1 A
    ((signal_pos p zero_lt_one n).trans_le (t 1)).ne').2.2.2.2
  exact ⟨fine_index h g q,t,z,zero_pf e h z⟩

#print axioms XuGap.MagneticGrid.WilsonPatch.vacuum_norm_read
#print axioms XuGap.MagneticGrid.WilsonPatch.zero_pf
#print axioms XuGap.MagneticGrid.WilsonPatch.fine_order
#print axioms XuGap.MagneticGrid.WilsonPatch.signal
#print axioms XuGap.MagneticGrid.WilsonPatch.signal_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.marked_point

end XuGap.MagneticGrid.WilsonPatch
