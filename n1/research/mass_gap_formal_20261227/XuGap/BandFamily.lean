import XuGap.RegularSlice
import XuGap.ChartActions

/-!
# Charges compatible with every pair of positive energy cutoffs

The compatibility is two-sided. The two outer bands of a transfer
matrix can have different upper energies.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

structure BandFamily (S : JointSpectrum H) (Q : ℝ → H →L[ℂ] H) : Prop where
  left : ∀ {b d : ℝ}, 0 < b → b ≤ d → S.cut b * Q d = Q b
  right : ∀ {b d : ℝ}, 0 < b → b ≤ d → Q d * S.cut b = Q b
  motion : ∀ {b : ℝ}, 0 < b → ∀ x, Commute (Q b) (S.move x)

variable (a : BandFamily S Q)

include a in
theorem BandFamily.scale (z : ℂ) : BandFamily S (fun d => z • Q d) where
  left hb hd := by rw [mul_smul_comm,a.left hb hd]
  right hb hd := by rw [smul_mul_assoc,a.right hb hd]
  motion hb x := (commute_scale (a.motion hb x).symm _).symm

include a in
theorem BandFamily.add (c : BandFamily S R) : BandFamily S (fun d => Q d + R d) where
  left hb hd := by rw [mul_add,a.left hb hd,c.left hb hd]
  right hb hd := by rw [add_mul,a.right hb hd,c.right hb hd]
  motion hb x := (a.motion hb x).add_left (c.motion hb x)

include a in
theorem BandFamily.mul (c : BandFamily S R) : BandFamily S (fun d => Q d * R d) where
  left hb hd := by
    rw [← mul_assoc,a.left hb hd]
    calc
      _ = Q _ * S.cut _ * R _ := by rw [a.right hb le_rfl]
      _ = _ := by rw [mul_assoc,c.left hb hd]
  right hb hd := by
    rw [mul_assoc,c.right hb hd]
    calc
      _ = Q _ * (S.cut _ * R _) := by rw [c.left hb le_rfl]
      _ = _ := by rw [← mul_assoc,a.right hb hd]
  motion hb x := (a.motion hb x).mul_left (c.motion hb x)

include a in
theorem BandFamily.comm {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    Commute (Q d) (S.cut b) := by
  rcases le_total b d with h|h
  · exact (a.right hb h).trans (a.left hb h).symm
  show Q d * S.cut b = S.cut b * Q d
  calc
    _ = Q d * S.cut d * S.cut b := by rw [a.right hd le_rfl]
    _ = S.cut b * (S.cut d * Q d) := by
      rw [mul_assoc,S.nested h,← mul_assoc,S.larger _ _ h,a.right hd le_rfl,a.left hd le_rfl]
    _ = _ := by rw [a.left hd le_rfl]

theorem spin_family {B : Fin 2 → ℝ → H →L[ℂ] H}
    (h : ∀ i, BandFamily S (B i)) (u : WeylPair) :
    BandFamily S (fun d => spinEval u fun i => B i d) :=
  ((h 0).scale (u 0)).add ((h 1).scale (u 1))

#print axioms XuGap.BandFamily.scale
#print axioms XuGap.BandFamily.add
#print axioms XuGap.BandFamily.mul
#print axioms XuGap.BandFamily.comm
#print axioms XuGap.spin_family

end XuGap
