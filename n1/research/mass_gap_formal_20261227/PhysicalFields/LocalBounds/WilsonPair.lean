import LocalBounds.WilsonImage
/-! A linear family of radial Wilson words from two independent
basis expansions. Their local coefficients, lengths, and decay
rates may all be different. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem Compose.wilson_decay_min {a b t C : ℝ}
    (hab : a ≤ b) (ht : 0 ≤ t) : C * Real.exp (-b*t) ≤ |C| * Real.exp (-a*t) :=
  mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hab) ht)) (Real.exp_pos _).le (abs_nonneg _)

def Compose.wilsonSum (X Y : WilsonWord E) : WilsonWord E where
  n := X.n + Y.n
  c := Fin.append X.c Y.c
  O := Fin.append X.O Y.O
  R t := X.R t + Y.R t
  local_c i t ht := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact X.local_c i t ht
    | right i => rw [Fin.append_right]; exact Y.local_c i t ht
  local_R t ht := (X.local_R t ht).add (Y.local_R t ht)
  measurable := X.measurable.add Y.measurable
  decay := by
    obtain ⟨A,δ,hδ,h⟩ := X.decay
    obtain ⟨B,ε,hε,k⟩ := Y.decay
    refine ⟨|A| + |B|,min δ ε,lt_min hδ hε,?_⟩
    filter_upwards [h,k,eventually_ge_atTop (0:ℝ)] with t hx hy ht
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (hx.trans (wilson_decay_min (min_le_left _ _) ht))
      (hy.trans (wilson_decay_min (min_le_right _ _) ht)))

theorem Compose.wilson_sum_field (X Y : WilsonWord E) (t : ℝ) :
    (wilsonSum X Y).field t = X.field t + Y.field t := by
  simp only [WilsonWord.field,wilsonSum,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  abel

def Compose.wilsonPair (X Y : WilsonWord E) (z : Z) : WilsonWord E :=
  wilsonSum (wilsonImage (z.1 • ContinuousLinearMap.id ℂ E) X)
            (wilsonImage (z.2 • ContinuousLinearMap.id ℂ E) Y)

def Compose.spinLinear (a b : E) : Z →ₗ[ℂ] E where
  toFun z := z.1 • a + z.2 • b
  map_add' z y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' c z := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,smul_add,RingHom.id_apply]

theorem Compose.wilson_pair_field (X Y : WilsonWord E) (z : Z) (t : ℝ) :
    (wilsonPair X Y z).field t = spinLinear (X.field t) (Y.field t) z := by
  rw [wilsonPair,wilson_sum_field,wilson_image,wilson_image]
  rfl

theorem Compose.wilson_pair_north (X Y : WilsonWord E) (t : ℝ) :
    (wilsonPair X Y UniformGradient.north).field t = X.field t := by
  rw [wilson_pair_field]
  simp [spinLinear,UniformGradient.north]

theorem Compose.wilson_pair_south (X Y : WilsonWord E) (t : ℝ) :
    (wilsonPair X Y UniformGradient.south).field t = Y.field t := by
  rw [wilson_pair_field]
  simp [spinLinear,UniformGradient.south]

#print axioms XuGap.Compose.wilson_decay_min
#print axioms XuGap.Compose.wilson_sum_field
#print axioms XuGap.Compose.wilson_pair_field
#print axioms XuGap.Compose.wilson_pair_north
#print axioms XuGap.Compose.wilson_pair_south
end XuGap
