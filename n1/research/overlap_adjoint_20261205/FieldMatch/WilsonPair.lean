import WilsonReflection
import WilsonLimits

/-!
# Combine the two radial expansions with their exact Wilson coefficients
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open UniformGradient
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def wilsonPair (X Y : WilsonWord E) (z : Z) : WilsonWord E where
  n := X.n + Y.n
  c := Fin.append X.c Y.c
  O := Fin.append (fun i => z.1 • X.O i) (fun i => z.2 • Y.O i)
  R t := z.1 • X.R t + z.2 • Y.R t
  local_c := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact X.local_c j
    rw [Fin.append_right]
    exact Y.local_c j
  local_R t ht := ((X.local_R t ht).smul z.1).add ((Y.local_R t ht).smul z.2)
  measurable := (X.measurable.const_smul z.1).add (Y.measurable.const_smul z.2)
  decay := by
    obtain ⟨C,r,hr,h⟩ := X.decay
    obtain ⟨B,s,hs,k⟩ := Y.decay
    refine ⟨‖z.1‖*|C|+‖z.2‖*|B|,min r s,lt_min hr hs,?_⟩
    filter_upwards [h,k,eventually_ge_atTop 0] with t ht kt hp
    have step (A u : ℝ) (hu : min r s ≤ u) : A * Real.exp (-u*t) ≤
        |A| * Real.exp (-(min r s)*t) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hu) hp)) (Real.exp_pos _).le (abs_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,add_mul,mul_assoc,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (ht.trans (step C r (min_le_left _ _)))
      (norm_nonneg _)) (mul_le_mul_of_nonneg_left (kt.trans (step B s (min_le_right _ _)))
        (norm_nonneg _))

theorem wilson_pair_field (X Y : WilsonWord E) (z : Z) (t : ℝ) :
    (wilsonPair X Y z).field t = z.1 • X.field t + z.2 • Y.field t := by
  simp only [WilsonWord.field,wilsonPair,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    smul_add,Finset.smul_sum,smul_comm z.1,smul_comm z.2]
  abel

def wilsonLinear (X Y : WilsonWord E) (t : ℝ) : Z →ₗ[ℂ] E where
  toFun z := z.1 • X.field t + z.2 • Y.field t
  map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' := by intro c y; simp [smul_add,smul_smul]

def wilsonZero : WilsonWord E where
  n := 0
  c := Fin.elim0
  O := Fin.elim0
  R := fun _ => 0
  local_c := fun i => Fin.elim0 i
  local_R _ _ := intervalIntegrable_const
  measurable := aestronglyMeasurable_const
  decay := ⟨0,1,one_pos,Eventually.of_forall fun _ => by simp⟩

#print axioms XuGap.EnergyUnits.wilson_pair_field

end EnergyUnits
end XuGap
