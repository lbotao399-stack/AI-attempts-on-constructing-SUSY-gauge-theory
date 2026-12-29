import XuGap.ActualStationaryRectangularRows948
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! Original Integrand §1: both columns receive the SAME
analytic wave, not conjugate waves. One same compressed inverse
gives its relative transition and exact source/range identities.
The argument applies to the full rectangular row variation. -/
noncomputable section
namespace XuGap.ActualStationaryRectangularWave948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryRectangularCompression948 XuGap.ActualStationaryRectangularRows948
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem relative_full_row (R D:Matrix J I ℂ) (P:Matrix I I ℂ)
    (L:Matrix I J ℂ) (hPP:P*P=P) (hLA:L*(R*P)=P) (z:ℂ):
    (R+z • D)*P=(1+z • ((D*P)*L))*(R*P):=by
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]
  rw [Matrix.mul_assoc (D*P) L (R*P),hLA,Matrix.mul_assoc D P P,hPP]

omit [DecidableEq I] in
theorem same_relative_inverse (A:Matrix J I ℂ) (P:Matrix I I ℂ)
    (L:Matrix I J ℂ) (F W:Matrix J J ℂ)
    (hAL:A*L=1) (hLA:L*A=P) (hPL:P*L=L)
    (hFW:F*W=1) (hWF:W*F=1):
    (F*A)*(L*W)=1 ∧ (L*W)*(F*A)=P ∧ P*(L*W)=L*W:=by
  constructor
  · calc
      _=F*((A*L)*W):=by simp only [Matrix.mul_assoc]
      _=1:=by rw [hAL,Matrix.one_mul,hFW]
  constructor
  · calc
      _=L*((W*F)*A):=by simp only [Matrix.mul_assoc]
      _=P:=by rw [hWF,Matrix.one_mul,hLA]
  · rw [←Matrix.mul_assoc,hPL]

omit [DecidableEq I] in
theorem actual_wave_inverse (R D:Matrix J I ℂ) (P:Matrix I I ℂ)
    (L:Matrix I J ℂ) (z:ℂ) (W:Matrix J J ℂ)
    (hPP:P*P=P) (hAL:(R*P)*L=1) (hLA:L*(R*P)=P) (hPL:P*L=L)
    (hf:(1+z • ((D*P)*L))*W=1) (hw:W*(1+z • ((D*P)*L))=1):
    ((R+z • D)*P)*(L*W)=1 ∧ (L*W)*((R+z • D)*P)=P ∧ P*(L*W)=L*W:=by
  rw [relative_full_row R D P L hPP hLA z]
  exact same_relative_inverse _ P L _ W hAL hLA hPL hf hw

section WaveColumns
variable {F G:Type*} [Fintype F] [Fintype G]
omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] [Fintype G] in
theorem literal_both_columns (AF0 AFs:Matrix J F ℂ) (AG0 AGs:Matrix J G ℂ)
    (B:Matrix F F ℂ) (w:ℂ):
    transitionRow (AF0+w • AFs) B (AG0+w • AGs)=
      transitionRow (AF0+AFs) B (AG0+AGs)+(w-1) • transitionRow AFs B AGs:=by
  unfold transitionRow
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul]
  ext i j
  cases j with
  | inl j => simp [sub_mul]
  | inr j => simp [sub_mul]
end WaveColumns

section GraphDifference
variable {G:Type*} [Fintype G]
omit [DecidableEq I] [Fintype I] in
theorem actual_graph_difference (T:Matrix G J ℂ) (W X:Matrix J J ℂ)
    (AG E:Matrix J G ℂ) (H:Matrix G G ℂ) (z:ℂ)
    (hW:W*(1+z • X)=1):
    -(T*W*(AG+z • E)*H)-(-(T*AG*H)) =
      z • (T*W*X*AG*H-T*W*E*H):=by
  have h1:W+z • (W*X)=1 := by simpa only [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] using hW
  have h2:1-W=z • (W*X):= sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h1.symm)
  have h3:T*AG*H-T*W*AG*H=z • (T*W*X*AG*H):=by
    calc
      _=T*(1-W)*AG*H:=by simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
      _=_:=by rw [h2,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul];simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,smul_sub,←h3]
  abel
end GraphDifference

end XuGap.ActualStationaryRectangularWave948
end
#print axioms XuGap.ActualStationaryRectangularWave948.relative_full_row
#print axioms XuGap.ActualStationaryRectangularWave948.same_relative_inverse
#print axioms XuGap.ActualStationaryRectangularWave948.actual_wave_inverse
#print axioms XuGap.ActualStationaryRectangularWave948.literal_both_columns

#print axioms XuGap.ActualStationaryRectangularWave948.actual_graph_difference
