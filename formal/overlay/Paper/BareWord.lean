import Paper.ChangeInitial
import Paper.HardSet
import Paper.HardWeight
import Paper.GaugePrior

/-! # The initial density on a closed plaquette set

Move the gauge measure as well as the color, seam and source. The
weight is the sharp exponential for a continuous real action. The
admissibility implication is required on the whole closed set. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Phase YM.CF.Paige
open YM.CF.Spire YM.CF.Brace YM.CF.Drapes YM.CF.Peaks YM.CF.Scroll YM.CF.Vault
open MeasureTheory Filter
open scoped Topology

variable {L m B : ℕ+} {j : ℕ} {o : Odd L.val} {Y : Pricing j L o (Thread j)}
    {e : ℝ} {P : Grasp Y B e} (K : Pearl P) (k : P.roundZ ≤ (CSide m B).val)
    {M : Male} (a : M.val = 1)
    {t : ℝ} (g : ∀ U ∈ hardSet (CSide m B * 2) t, Guard (fun z => toE (U z)) e)
    (F : Skin m B → ℝ)
open Classical in
/-- The hard threshold and the initial state, with the full real action as argument. -/
def initial (P : Grasp Y B e) (M : Male) (t : ℝ) (F : Skin m B → ℝ)
    (V : Skin m B) : Wave (Single (CSide m B)) :=
  if ∀ p, group.chord (YM.Lattice.faceValue V p) ≤ t then
    Complex.exp (-(F V : ℂ)) • changeM P V M else 0

/-- The gauge weight on exactly the same support in target link coordinates. -/
def hardWeight (t : ℝ) (F : Skin m B → ℝ) (U : GaugeField (CSide m B * 2)) : ℝ :=
  (hardSet _ t).indicator (fun W => Real.exp (-F (fun z => toE (W z)))) U

theorem initial_eq (P : Grasp Y B e) (M : Male) (t : ℝ) (F : Skin m B → ℝ)
    (U : GaugeField (CSide m B * 2)) :
    initial P M t F (fieldEquiv _ U) =
      (hardWeight t F U : ℂ) • changeM P (fieldEquiv _ U) M := by
  classical
  unfold initial hardWeight
  by_cases b : U ∈ hardSet _ t
  · rw [if_pos (show ∀ p, group.chord (YM.Lattice.faceValue (fieldEquiv _ U) p) ≤ t from b),
      Set.indicator_of_mem b,Complex.ofReal_exp,Complex.ofReal_neg]
    rfl
  rw [if_neg (show ¬∀ p, group.chord (YM.Lattice.faceValue (fieldEquiv _ U) p) ≤ t from b),
    Set.indicator_of_notMem b,Complex.ofReal_zero,zero_smul]

include K k a g in
theorem initial_word (U : GaugeField (CSide m B * 2)) (A : Grassmann (CSide m B)) :
    inner ℂ (mateK _) (acts (sourceOperator A)
      (initial P M t F (fieldEquiv _ U))) * massIntegral (CSide m B) =
      (hardWeight t F U : ℂ) * berezin (gaussian (onSpin chargeConj *
        overlap (opposite (CSide m B)) (fermionLinks U)) * A) := by
  rw [initial_eq,map_smul,inner_smul_right,mul_assoc]
  by_cases b : U ∈ hardSet _ t
  · exact congrArg ((hardWeight t F U : ℂ) * ·) (change_word K k M a U (g U b) A)
  rw [hardWeight,Set.indicator_of_notMem b,Complex.ofReal_zero,zero_mul,zero_mul]

include K k a g in
theorem initial_vacuum (U : GaugeField (CSide m B * 2)) :
    inner ℂ (mateK _) (initial P M t F (fieldEquiv _ U)) =
      (hardWeight t F U : ℂ) * gluinoIntegral (opposite (CSide m B)) (fermionLinks U) 0 0 := by
  rw [initial_eq,inner_smul_right]
  by_cases b : U ∈ hardSet _ t
  · exact congrArg ((hardWeight t F U : ℂ) * ·) (change_vacuum K k M a U (g U b)).2
  rw [hardWeight,Set.indicator_of_notMem b,Complex.ofReal_zero,zero_mul,zero_mul]

theorem hard_regular (P : Grasp Y B e)
    (g : ∀ U ∈ hardSet (CSide m B * 2) t, Guard (fun z => toE (U z)) e)
    (U : GaugeField (CSide m B * 2)) (u : U ∈ hardSet _ t) :
    Regular (fermionLinks U) := by
  let V := fun z => toE (U z)
  have f : (fun z => ofE (links V z)) = fermionLinks U := links_is U
  exact f ▸ (same_band (links V)).mp (plaq_lens P.baseY (g U u))

theorem hard_continuous (p : Continuous F) :
    Continuous (fun U : GaugeField (CSide m B * 2) => F (fun z => toE (U z))) :=
  p.comp (continuous_pi fun i => continuous_toE.comp (continuous_apply i))

include K k a g

theorem initial_integrable (p : Continuous F) (u : 0 < t)
    {O : GaugeField (CSide m B * 2) → Grassmann (CSide m B)} (h : Tame O) :
    Integrable (fun V => inner ℂ (mateK _)
      (acts (sourceOperator (O ((fieldEquiv _).symm V))) (initial P M t F V)))
      (YM.Wilson.prior group (CSide m B * 2)) := by
  have z := (hard_integral _ (hard_closed _ t) (hard_neighborhood _ u)
    _ (hard_continuous F p) (hard_regular P g) h).1
  apply (integrable_prior _ _).mpr
  apply (z.div_const (massIntegral (CSide m B))).congr
  exact ae_of_all _ fun U => (div_eq_iff mass_ne).mpr (initial_word K k a g F U (O U)).symm

/-- The vacuum is strictly positive after integration against the flow's Haar measure. -/
theorem initial_positive (p : Continuous F) (u : 0 < t) :
    0 < ∫ V, inner ℂ (mateK _) (initial P M t F V)
      ∂YM.Wilson.prior group (CSide m B * 2) := by
  have z := (hard_integral _ (hard_closed _ t) (hard_neighborhood _ u)
    _ (hard_continuous F p) (hard_regular P g) (tame_const (1 : Grassmann (CSide m B)))).2
  rw [← integral_prior]
  exact z.trans_eq (integral_congr_ae (ae_of_all _ fun U => (initial_vacuum K k a g F U).symm))

theorem initial_integral (O : GaugeField (CSide m B * 2) → Grassmann (CSide m B)) :
    (∫ U, (hardWeight t F U : ℂ) * berezin (gaussian (onSpin chargeConj *
      overlap (opposite (CSide m B)) (fermionLinks U)) * O U) ∂gaugeMeasure (CSide m B * 2)) =
    (∫ V, inner ℂ (mateK _)
      (acts (sourceOperator (O ((fieldEquiv _).symm V))) (initial P M t F V))
        ∂YM.Wilson.prior group (CSide m B * 2)) * massIntegral (CSide m B) := by
  rw [← integral_prior,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun U => (initial_word K k a g F U (O U)).symm)

theorem initial_denominator :
    (∫ U, (hardWeight t F U : ℂ) * berezin (gaussian (onSpin chargeConj *
      overlap (opposite (CSide m B)) (fermionLinks U))) ∂gaugeMeasure (CSide m B * 2)) =
    (∫ V, inner ℂ (mateK _) (initial P M t F V)
      ∂YM.Wilson.prior group (CSide m B * 2)) * massIntegral (CSide m B) := by
  rw [← integral_prior,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change _ = inner ℂ (mateK _) (initial P M t F (fieldEquiv _ U)) * _
  rw [initial_vacuum K k a g]
  apply masked_vacuum
  exact fun W w => hard_regular P g W (Set.mem_of_indicator_ne_zero w)

/-- The normalization is taken only after the two Haar integrals. -/
theorem initial_quotient (p : Continuous F) (u : 0 < t)
    {O : GaugeField (CSide m B * 2) → Grassmann (CSide m B)} (h : Tame O) :
    let f := fun V => inner ℂ (mateK _)
      (acts (sourceOperator (O ((fieldEquiv _).symm V))) (initial P M t F V))
    let Z := ∫ V, inner ℂ (mateK _) (initial P M t F V)
      ∂YM.Wilson.prior group (CSide m B * 2)
    Integrable f (YM.Wilson.prior group (CSide m B * 2)) ∧ 0 < Z ∧
    (∫ U, (hardWeight t F U : ℂ) * berezin (gaussian (onSpin chargeConj *
      overlap (opposite (CSide m B)) (fermionLinks U)) * O U) ∂gaugeMeasure (CSide m B * 2)) /
    (∫ U, (hardWeight t F U : ℂ) * berezin (gaussian (onSpin chargeConj *
      overlap (opposite (CSide m B)) (fermionLinks U))) ∂gaugeMeasure (CSide m B * 2)) =
      (∫ V, f V ∂YM.Wilson.prior group (CSide m B * 2)) / Z := by
  intro f Z
  refine ⟨initial_integrable K k a g F p u h,initial_positive K k a g F p u,?_⟩
  rw [initial_integral K k a g,initial_denominator K k a g,mul_div_mul_right _ _ mass_ne]

end
end Paper.Occupied
