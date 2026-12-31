import ChargedWave.OnePrice
import ChargedWave.Amplitudes

/-! The scale and mesh normalizations in the comparison of the even field. Fixed relative error below one suffices. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} {R : Renormalization tr} {n : Names} {f g : Test}
  {h a A C κ η : ℝ} {l : Chart}

theorem modulus_band {z : ℂ} (p : 0 < κ) (e : ‖z - κ‖ ≤ η * κ) :
    (1-η)*κ ≤ ‖z‖ ∧ ‖z‖ ≤ (1+η)*κ := by
  have v := norm_sub_norm_le (κ:ℂ) z
  have w := norm_sub_norm_le z (κ:ℂ)
  rw [norm_sub_rev] at v
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p] at v w
  constructor <;> linarith

theorem comparison_even (o : TimeOrdered ![f,g]) (hp : 0 < h) (pa : 0 < a)
    (pk : 0 < κ) (q : η < 1) (v : Along (Price l a A C))
    (u : Along fun m i N => ‖(finite R n f g h l m i N).plus - κ‖ ≤ η * κ) : SumSource R n :=
  sum_of_price o hp pa (mul_pos (sub_pos.mpr q) pk) v
    (u.mono fun _ _ _ => modulus_band pk)

def EvenSource (R : Renormalization tr) (n : Names) : Prop :=
  ∀ f g : Test, TimeOrdered ![f,g] →
    (∀ x ∈ tsupport f, ‖x‖ < 1) → (∀ x ∈ tsupport g, ‖x‖ < 1) →
    ∀ I : ℝ, 0 < I → profileValue f g = I →
      ∃ (l : Chart) (a₀ mesh h a A C η : ℝ),
        0 < a₀ ∧ 0 < mesh ∧ 0 < h ∧ 0 < a ∧ η < 1 ∧
        Along (Price l a A C) ∧
        Along fun m i N =>
          let k := 2 * coeff a₀ mesh I
          ‖(finite R n f g h l m i N).plus - k‖ ≤ η * k

theorem from_even (v : EvenSource R n) : SumSource R n := by
  obtain ⟨f',g',t,p,q,I,r,u⟩ := positive_profile
  obtain ⟨l',a₀,mesh,h',a',A',C',η',x,y,hp,pa,z,w,o⟩ := v f' g' t p q I r u
  exact comparison_even t hp pa (mul_pos zero_lt_two (coeff_pos x y r)) z w o

theorem pair_of_even {P : Programme} (v : EvenSource P.R n) : Pair P n :=
  pair_of_sum (from_even v)

end ChargedWave

#print axioms ChargedWave.modulus_band
#print axioms ChargedWave.comparison_even
#print axioms ChargedWave.from_even
#print axioms ChargedWave.pair_of_even
