import XuGap.ActualD01HistoryHighBound
import XuGap.CenteredEquation
namespace XuGap.ActualD01OriginalMaskedLinearity
noncomputable section
open scoped Matrix
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01HistoryWindow
open XuGap.OriginalMeasure.Occupied
variable {n:ℕ} [NeZero n]
/-- Raw ordered two-field coefficient in the actual original exterior bra,
valid before any invertibility, Pfaffian division or gauge assumption. -/
theorem original_two_word_bra (U:Config n) (u v:Slot n → ℂ):
    fieldWord U masslessTuning 2 ![u,v]=original U (raw v (raw u 1)) := by
  rw [original,←field_read]
  simp [blade,raw_apply,gen,ExteriorAlgebra.ιMulti_succ_apply,Matrix.vecTail]
theorem original_two_add_left (U:Config n) (u v w:Slot n → ℂ):
    fieldWord U masslessTuning 2 ![u+v,w]=
      fieldWord U masslessTuning 2 ![u,w]+fieldWord U masslessTuning 2 ![v,w] := by
  simp only [original_two_word_bra,map_add,LinearMap.add_apply]
theorem original_two_add_right (U:Config n) (u v w:Slot n → ℂ):
    fieldWord U masslessTuning 2 ![u,v+w]=
      fieldWord U masslessTuning 2 ![u,v]+fieldWord U masslessTuning 2 ![u,w] := by
  simp only [original_two_word_bra,map_add,LinearMap.add_apply]
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω] (h:HaarHistory r (Ω:=Ω))
/-- Arbitrary exact finite mask on the original line, with original uncut denominator. -/
def maskedRows (E:Ω → Op r.geometry.n) (f g:Ω → r.slots → ℂ) (ω:Ω):Fin 2 → r.slots → ℂ:=
  ![f ω ᵥ* E ω,g ω]
theorem masked_density_add_mask (E F:Ω → Op r.geometry.n) (f g:Ω → r.slots → ℂ) (ω:Ω):
    historyDensity r h 2 (maskedRows r (fun ω=>E ω+F ω) f g) ω=
      historyDensity r h 2 (maskedRows r E f g) ω+
      historyDensity r h 2 (maskedRows r F f g) ω := by
  unfold historyDensity maskedRows
  rw [Matrix.vecMul_add,original_two_add_left,mul_add,add_div]
theorem masked_density_add_left (E:Ω → Op r.geometry.n) (f f' g:Ω → r.slots → ℂ) (ω:Ω):
    historyDensity r h 2 (maskedRows r E (fun ω=>f ω+f' ω) g) ω=
      historyDensity r h 2 (maskedRows r E f g) ω+
      historyDensity r h 2 (maskedRows r E f' g) ω := by
  unfold historyDensity maskedRows
  rw [Matrix.add_vecMul,original_two_add_left,mul_add,add_div]
theorem masked_density_add_right (E:Ω → Op r.geometry.n) (f g g':Ω → r.slots → ℂ) (ω:Ω):
    historyDensity r h 2 (maskedRows r E f (fun ω=>g ω+g' ω)) ω=
      historyDensity r h 2 (maskedRows r E f g) ω+
      historyDensity r h 2 (maskedRows r E f g') ω := by
  unfold historyDensity maskedRows
  rw [original_two_add_right,mul_add,add_div]
/-- Exact comparison error decomposition at every gauge/history record.
No independence or separate source normalization, and valid at deficient rank. -/
theorem masked_density_telescope (E:Ω → Op r.geometry.n)
    (B₁ B₂ T₁ T₂:Ω → r.slots → ℂ) (ω:Ω):
    historyDensity r h 2 (maskedRows r E B₁ B₂) ω=
      historyDensity r h 2 (maskedRows r E T₁ T₂) ω+
      historyDensity r h 2 (maskedRows r E (fun ω=>B₁ ω-T₁ ω) B₂) ω+
      historyDensity r h 2 (maskedRows r E T₁ (fun ω=>B₂ ω-T₂ ω)) ω := by
  have he₁:B₁=fun ω=>T₁ ω+(B₁ ω-T₁ ω):=by funext x; abel
  have he₂:B₂=fun ω=>T₂ ω+(B₂ ω-T₂ ω):=by funext x; abel
  calc
    _=historyDensity r h 2 (maskedRows r E T₁ B₂) ω+
      historyDensity r h 2 (maskedRows r E (fun ω=>B₁ ω-T₁ ω) B₂) ω:=by
        rw [show maskedRows r E B₁ B₂=maskedRows r E (fun ω=>T₁ ω+(B₁ ω-T₁ ω)) B₂ from congrArg (fun f=>maskedRows r E f B₂) he₁]
        exact masked_density_add_left r h E T₁ (fun ω=>B₁ ω-T₁ ω) B₂ ω
    _=_:=by
      rw [show maskedRows r E T₁ B₂=maskedRows r E T₁ (fun ω=>T₂ ω+(B₂ ω-T₂ ω)) from congrArg (maskedRows r E T₁) he₂,
        masked_density_add_right r h E T₁ T₂ (fun ω=>B₂ ω-T₂ ω)]
      abel
#print axioms original_two_word_bra
#print axioms original_two_add_left
#print axioms original_two_add_right
#print axioms masked_density_add_mask
#print axioms masked_density_add_left
#print axioms masked_density_add_right
#print axioms masked_density_telescope
end
end XuGap.ActualD01OriginalMaskedLinearity
