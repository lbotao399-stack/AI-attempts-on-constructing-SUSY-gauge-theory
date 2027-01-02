import Cutoff.Flow
import Cutoff.Stars
import Cutoff.Sources

/-! # The product of independent labels drops out of bare observables -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)

theorem city_integral (n : Side) (f : Config SU.group (n*2) → ℂ) :
    (∫ W, f W.1 ∂city n) = ∫ U, f (fun i => toE (U i)) ∂gaugeMeasure (n*2) := by
  rw [city,integral_fun_fst,probReal_univ,one_smul,prior_integral]

include a in
theorem flow_scalar (U : GaugeField (CSide m B * 2)) (h : Regular (fermionLinks U)) (z : ℂ) :
    z * berezin (gaussian (onSpin chargeConj * overlap (opposite _) (fermionLinks U))) =
      beamZ (CSide m B) (z • changeM P (fun i => toE (U i)) M) *
        massIntegral (CSide m B) := by
  rw [flow_normalization P M a U h, bare_vector,beamZ,beamZ,inner_smul_right,mul_assoc]

include a in
theorem flow_nonneg (U : GaugeField (CSide m B * 2)) (h : Regular (fermionLinks U)) (s : ℝ) :
    0 ≤ beamZ (CSide m B) (Complex.exp (-(s:ℂ)) • changeM P (fun i => toE (U i)) M) := by
  rw [beamZ,inner_smul_right,← Complex.ofReal_neg,← Complex.ofReal_exp]
  change 0 ≤ (Real.exp (-s):ℂ) * beamZ _ _
  rw [← flow_coefficient P M a U h (opposite _)]
  exact mul_nonneg (by exact_mod_cast (Real.exp_pos (-s)).le) (gluino_nonneg _ _ h)

end Paper.CutComparison
end

/-! ## From the fine mask to regularity of the coarse overlap -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
variable {N : Side} {t : ℝ}

lemma twice_regular (r : t ≤ 1/480) {U : GaugeField (N*2)}
    (v : U ∈ hard N t) : Regular (fermionLinks U) := by
  have q : ∀ x i j, i ≠ j → size (plaquette U x i j) ≤ t := by
    intro x i j ij
    rcases lt_or_gt_of_ne ij with l|g
    · exact (hard_iff ..).mp v x i j l
    rw [plaquette_flip,size_inv]
    exact (hard_iff ..).mp v x j i g
  intro x i j ij
  have c := loop_size U q x ij
  have b := adjoint_near (plaquette (fermionLinks U) x i j)
  change _ ≤ 2*size _ at b
  linarith

include a in
open Classical in
lemma masked_coefficient (r : t ≤ 1/480) (S : Config SU.group (Domain m B) → ℝ)
    (f : Config SU.group (Domain m B) → ℂ) (U : GaugeField (Domain m B)) :
    let V := configuration _ U
    f V * beamZ (CSide m B) (if ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ t then
        Complex.exp (-(S V:ℂ)) • changeM P V M else 0) * massIntegral (CSide m B) =
      (hard (CSide m B) t).indicator (fun W =>
        (Real.exp (-S (configuration _ W)):ℂ) * reading
          (fun Z => f (configuration _ Z) • 1) W) U := by
  classical
  dsimp only
  split
  · next h =>
    have v : U ∈ hard (CSide m B) t := h
    rw [Set.indicator_of_mem v,← Complex.ofReal_neg,← Complex.ofReal_exp,
      mul_assoc,configuration_apply U,← flow_scalar P M a U (twice_regular r v)]
    simp only [reading,map_smul,smul_eq_mul]
    rw [mul_left_comm]
    change _ = _ * (_ * berezin (_ * 1))
    rw [mul_one]
    rfl
  next h =>
    have v : U ∉ hard (CSide m B) t := h
    rw [Set.indicator_of_notMem v,beamZ,inner_zero_right,mul_zero,zero_mul]

end Paper.CutComparison
end

/-! ## Equivalence of the two gauge integrals with arbitrary gauge observables -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
variable {t : ℝ} (r : t ≤ 1/480) (S : Config SU.group (Domain m B) → ℝ)
    (f : Config SU.group (Domain m B) → ℂ)
include a r
open Classical

theorem masked_integral :
    (∫ W, f W.1 * beamZ (CSide m B)
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 M else 0) ∂city (CSide m B)) *
      massIntegral (CSide m B) =
    ∫ U in hard (CSide m B) t,
      (Real.exp (-S (configuration _ U)):ℂ) * reading (fun Z => f (configuration _ Z) • 1) U
      ∂gaugeMeasure (Domain m B) := by
  let g (V : Config SU.group (Domain m B)) := f V * beamZ (CSide m B)
    (if ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ t then
      Complex.exp (-(S V:ℂ)) • changeM P V M else 0)
  change (∫ W, g W.1 ∂city _) * _ = _
  rw [city_integral,← integral_mul_const,← integral_indicator (hard_closed _ _).measurableSet]
  exact integral_congr_ae (ae_of_all _ fun U => masked_coefficient P M a r S f U)

end Paper.CutComparison
end

/-! ## Absolute integrability on the event for every tame ordered source -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
variable {N : Side} {t : ℝ} (r : t ≤ 1/480)
include r

theorem hard_integrable {S : GaugeField (N*2) → ℝ} (q : Continuous S)
    {O : GaugeField (N*2) → Grassmann N} (v : Tame O) :
    IntegrableOn (fun U => (Real.exp (-S U):ℂ) * reading O U) (hard N t) (gaugeMeasure (N*2)) := by
  have c := Complex.continuous_ofReal.comp (Real.continuous_exp.comp q.neg)
  have d := (((tame_gaussian (masked_entry (form_continuous (opposite N)))).mul v).map
    berezinOn).smul c.measurable (continuous_bounded c)
  obtain ⟨n,C,b⟩ := tame_scalar d
  have i := Integrable.of_bound (μ:=gaugeMeasure (N*2)) n.aestronglyMeasurable C (ae_of_all _ b)
  apply i.integrableOn.congr_fun _ (hard_closed N t).measurableSet
  intro U u
  dsimp only
  rw [masked_eq _ (twice_regular r u)]
  rfl

open Classical in
include a in
theorem city_finite {S : Config SU.group (Domain m B) → ℝ}
    (q : Continuous (fun U => S (configuration _ U)))
    {f : Config SU.group (Domain m B) → ℂ}
    (g : Measurable f) (k : ∃ C, ∀ V, ‖f V‖ ≤ C) :
    Integrable (fun W => f W.1 * beamZ (CSide m B)
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 M else 0)) (city (CSide m B)) := by
  let l (V : Config SU.group (Domain m B)) := f V * beamZ (CSide m B)
    (if ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ t then
      Complex.exp (-(S V:ℂ)) • changeM P V M else 0)
  suffices i : Integrable l (prior SU.group (Domain m B)) from i.comp_fst _
  apply ((product_haar (Domain m B)).integrable_comp_emb (configuration _).measurableEmbedding).mp
  apply (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (mass_ne (N:=CSide m B))) _).mp
  obtain ⟨C,b⟩ := k
  have v := Tame.smul (g.comp (configuration _).measurable) ⟨C,fun U => b (configuration _ U)⟩
    (tame_const (1 : Grassmann (CSide m B)))
  exact ((hard_integrable r q v).integrable_indicator (hard_closed _ _).measurableSet).congr
    (ae_of_all _ fun U => (masked_coefficient P M a r S f U).symm)

end Paper.CutComparison
end

/-! ## Strict positivity at every positive permitted radius -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
variable {N : Side} {t : ℝ} (r : t ≤ 1/480) (p : 0 < t)
    {S : GaugeField (N*2) → ℝ}
include r

lemma bare_eval (S : GaugeField (N*2) → ℝ) :
    (∫ U in hard N t, (Real.exp (-S U):ℂ) * reading 1 U ∂gaugeMeasure (N*2)) =
      ((∫ U in hard N t, Real.exp (-S U) * (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
        ∂gaugeMeasure (N*2) : ℝ):ℂ) * massIntegral N := by
  rw [← integral_complex_ofReal,← integral_mul_const]
  refine integral_congr_ae ((ae_restrict_mem (hard_closed N t).measurableSet).mono fun U h => ?_)
  have u := twice_regular r h
  dsimp only
  change _ * berezin (_ * 1) = _
  rw [mul_one,← massless,gluino_berezin _ _ u,Complex.ofReal_mul,
    Complex.conj_eq_iff_re.mp (gluino_real _ _ u 0),mul_assoc]

include p in
theorem bare_positive (q : Continuous S) :
    0 < ∫ U in hard N t, Real.exp (-S U) * (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
      ∂gaugeMeasure (N*2) := by
  have k := (hard_closed N t).measurableSet
  have g : ContinuousOn (fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re)
      (hard N t) := Complex.continuous_re.comp_continuousOn
        ((integral_continuous (opposite N) 0 0).comp links_continuous.continuousOn
          (fun _ h => twice_regular r h))
  have i : IntegrableOn (fun U => Real.exp (-S U) * (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re)
      (hard N t) (gaugeMeasure (N*2)) :=
    ((Real.continuous_exp.comp q.neg).continuousOn.mul g).integrableOn_compact
    (μ:=gaugeMeasure (N*2)) (hard_closed N t).isCompact
  rw [←integral_indicator k,integral_pos_iff_support_of_nonneg
    (Set.indicator_nonneg fun U h => mul_nonneg (Real.exp_pos _).le
      (Complex.le_def.mp (gluino_nonneg _ _ (twice_regular r h))).1)
    (i.integrable_indicator k)]
  have d : 0 < (gluinoIntegral (opposite N) (fermionLinks (trivialField (N*2))) 0 0).re := by
    rw [links_trivial]
    exact (Complex.lt_def.mp (gluino_free _)).1
  refine Measure.measure_pos_of_mem_nhds (gaugeMeasure (N*2)) (x:=trivialField (N*2)) ?_
  apply Filter.mem_of_superset (inter_mem (hard_free p)
    ((g.continuousAt (hard_free p)).eventually (lt_mem_nhds d)))
  intro U h
  rw [Function.mem_support,Set.indicator_of_mem h.1]
  exact (mul_pos (Real.exp_pos _) h.2).ne'

end Paper.CutComparison
end

/-! ## The exact finite partition and its normalization -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
variable {t : ℝ} (r : t ≤ 1/480) (p : 0 < t) (S : Config SU.group (Domain m B) → ℝ)
include a r
open Classical

theorem partition_eval :
    (∫ W, beamZ (CSide m B)
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 M else 0) ∂city (CSide m B)) * massIntegral (CSide m B) =
      ∫ U in hard (CSide m B) t, (Real.exp (-S (configuration _ U)):ℂ) * reading 1 U
        ∂gaugeMeasure (Domain m B) := by
  simpa only [one_mul,one_smul,Pi.one_def] using masked_integral P M a r S (fun _ => 1)

include p in
theorem partition_positive (q : Continuous (fun U => S (configuration _ U))) :
    0 < (∫ W, beamZ (CSide m B)
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 M else 0) ∂city (CSide m B)) := by
  have d := partition_eval P M a r S
  rw [bare_eval r] at d
  rw [mul_right_cancel₀ mass_ne d]
  exact_mod_cast bare_positive r p q

theorem gauge_ratio (f : Config SU.group (Domain m B) → ℂ) :
    (∫ W, f W.1 * beamZ (CSide m B)
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 M else 0) ∂city (CSide m B)) /
      (∫ W, beamZ (CSide m B)
        (if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
          Complex.exp (-(S W.1:ℂ)) • changeM P W.1 M else 0) ∂city (CSide m B)) =
    (∫ U in hard (CSide m B) t, (Real.exp (-S (configuration _ U)):ℂ) * reading (fun Z => f (configuration _ Z) • 1) U
      ∂gaugeMeasure (Domain m B)) /
    (∫ U in hard (CSide m B) t, (Real.exp (-S (configuration _ U)):ℂ) * reading 1 U
      ∂gaugeMeasure (Domain m B)) := by
  rw [← masked_integral P M a r S f,← partition_eval P M a r S,
    mul_div_mul_right _ _ mass_ne]

end Paper.CutComparison
end

/-! ## Specialization to the partition functional carried by the block transformation -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
variable {t : ℝ} (r : t ≤ 1/480) (S : Config SU.group (Domain m B) → ℝ)
    (R : GramM (mid m B)) (A : Loom (mid m B))
include a r
open Classical

theorem partitionZ_bare
    (d : ∀ᵐ W ∂city (mid m B), denZ R P A W =
      if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 M else 0) :
    partitionZ R P A * massIntegral (mid m B) =
      ∫ U in hard (mid m B) t, (Real.exp (-S (configuration _ U)):ℂ) * reading 1 U
        ∂gaugeMeasure (Domain m B) := by
  refine Eq.trans ?_ (partition_eval P M a r S)
  exact congrArg (· * massIntegral (mid m B))
    (integral_congr_ae (d.mono fun _ h => congrArg (beamZ _) h))

end Paper.CutComparison
end
