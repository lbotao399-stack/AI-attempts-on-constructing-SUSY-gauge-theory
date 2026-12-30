import ThermalWords.Polarization

/-! The smooth chiral kernel in the normalization of the physical overlap. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable {K : A} {R : Op n}

def soft (R : Op n) : Op n :=
  (1/2:ℂ) • (1 + chir * ((2:ℂ) • R - 1))

theorem chir_letter (i j : Slot n) :
    chir i j = if i = j then (if occupation i then 1 else -1) else 0 := by
  rcases i with ⟨x,a,c⟩
  rcases j with ⟨y,b,d⟩
  by_cases t : x = y ∧ c = d
  · obtain ⟨rfl,rfl⟩ := t
    fin_cases a <;> fin_cases b <;> norm_num [chir,liftSpin,gradingSpin,occupation]
  · have he : ¬(x=y ∧ a=b ∧ c=d) := fun h => t ⟨h.1,h.2.2⟩
    simp [chir,liftSpin,t,he]

theorem rows_chir (x : Slot n → A) (i : Slot n) :
    rows chir x i = if occupation i then x i else -(x i) := by
  simp [rows,chir_letter,ite_smul]

theorem rows_sub (M P : Op n) (x : Slot n → A) : rows (M-P) x = rows M x - rows P x := by
  ext i
  simp [rows,sub_smul,Finset.sum_sub_distrib]

theorem rows_soft (S : Op n) (x : Slot n → A) (i : Slot n) :
    rows (soft S) x i =
      if occupation i then rows S x i else x i - rows S x i := by
  rw [soft,rows_scale,rows_add,rows_one,rows_mul,rows_sub,rows_scale,rows_one]
  simp only [Pi.smul_apply,Pi.add_apply,rows_chir,Pi.sub_apply]
  split <;> module

theorem quiet_rows (e : rows R (fullColumn F K) =
    fun i => Complex.I • (F.removal i * K)) :
    (fun i => surplus F i * K) = rows (soft R) (fullColumn F K) := by
  funext i
  rw [rows_soft,e,quiet_col,smul_mul_assoc,fullColumn,complete_col,smul_mul_assoc,add_mul]
  split <;> simp [smul_add]

#print axioms ThermalWords.soft
#print axioms ThermalWords.chir_letter
#print axioms ThermalWords.rows_chir
#print axioms ThermalWords.rows_sub
#print axioms ThermalWords.rows_soft
#print axioms ThermalWords.quiet_rows

end ThermalWords
end
