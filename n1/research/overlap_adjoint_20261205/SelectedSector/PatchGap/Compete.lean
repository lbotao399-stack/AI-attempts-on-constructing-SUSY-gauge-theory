import PatchGap.Transport

/-! The normalized pair objective is preserved on every competitor. In particular, gauge covariance of the minimizing branch follows before differentiating. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]

open ActualU1GaugeAdmissionU01
variable (g : Site n → SU2) (V : Config n) (f : Fan n S J)

theorem transport_word {x y : Site n} {p : List Step} (e : endSigned x p = y) :
    word (gauge g V) (letters x p) = wrap (g x) (g y) (word V (letters x p)) := by
  subst y
  exact (path_gauge g V ((x,0),0) (letters_path x p)).1

def Fan.move (r : S) (g : Site n → SU2) (h : S → SU2) :=
  fun x => transport (g (f.site r)) (g (f.site x)) (h x)

omit [Fintype S] in
theorem Fan.move_back (r : S) (h : S → SU2) : f.move r g (f.move r g⁻¹ h) = h :=
  funext fun _ => transport_back _ _ _

omit [Fintype S] in
theorem Fan.rooted (r : S) {h : S → SU2} (e : h r = 1) : f.move r g h r = 1 := by
  rw [move,e,transport_one]

theorem Fan.energy (r : S) (h : S → SU2) :
    PatchGap.energy (f.inputs (gauge g V)) (f.move r g h) = PatchGap.energy (f.inputs V) h := by
  rw [inputs,inputs,average_energy _ _ f.total,average_energy _ _ f.total]
  have b (x y : S) (j : J) :
      word (gauge g V) (f.list x y j) =
        wrap (g (f.site x)) (g (f.site y)) (word V (f.list x y j)) :=
    transport_word g V (f.ends x y j)
  simp only [b,move,sandwich,scalar_frame]

theorem Fan.minimum (r : S) {h : S → SU2} (d : minimal (f.inputs V) h) :
    minimal (f.inputs (gauge g V)) (f.move r g h) := by
  intro k
  have a := d (f.move r g⁻¹ k)
  rw [← f.energy g V r,← f.energy g V r,move_back] at a
  exact a

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.transport_word
#print axioms XuGap.PatchGap.Fan.move
#print axioms XuGap.PatchGap.Fan.move_back
#print axioms XuGap.PatchGap.Fan.rooted
#print axioms XuGap.PatchGap.Fan.energy
#print axioms XuGap.PatchGap.Fan.minimum
