import XuGap.OriginalCompleteRawJointMeasure851

/-!
# Measurability and positivity of the complete site, bond and tree kernel

All hypotheses concern the actual data at the held input. The bond
table reads the entire site choice. The tree table reads both.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

theorem roster_continuous {K : Type} [Fintype K] (y : ℝ) :
    Continuous (fun p : (K → SU2) × (K → SU2) => originalRawRosterDensity944 y p.1 p.2) := by
  unfold originalRawRosterDensity944
  apply continuous_finset_prod
  intro i _
  unfold originalNativeBondDensity944
  exact ((originalNativeBondRawContinuous944 y).comp
    (((continuous_apply i).comp continuous_snd).mul
      ((continuous_apply i).comp continuous_fst).inv)).div_const _

variable {n m : ℕ} {S O : Type} [MeasurableSpace S] {A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    (D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y)

structure Policy : Prop where
  noise : 0 ≤ y
  sites : ∀ j a, Measurable fun x => D.s x (D.U x) j a
  bonds : ∀ i e b, Measurable fun x => D.b x (D.U x) i e b
  trees : ∀ i j t, Measurable fun x => D.t x (D.U x) i j t
  predictor : ∀ R k, Measurable fun x => D.Q x R k
  sites_nn : ∀ x j a, 0 ≤ D.s x (D.U x) j a
  bonds_nn : ∀ x i e b, 0 ≤ D.b x (D.U x) i e b
  trees_nn : ∀ x i j t, 0 ≤ D.t x (D.U x) i j t

variable {D} (P : Policy D)
include P

omit [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)] in
theorem Policy.weight_positive (x : S) (R : OriginalWholeTag944 m A B T) :
    0 ≤ wholeTagWeight D x R :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => P.sites_nn x _ _)
    (Finset.prod_nonneg fun _ _ => P.bonds_nn x _ _ _)) (P.trees_nn x _ _ _)

theorem Policy.weight_measurable :
    Measurable (fun p : S × OriginalWholeTag944 m A B T => wholeTagWeight D p.1 p.2) := by
  apply measurable_from_prod_countable
  intro R
  unfold wholeTagWeight originalWholeWeight944
  have hs := Finset.measurable_prod
    (f := fun j x => D.s x (D.U x) j (R.1 j)) Finset.univ
    (fun j _ => P.sites j (R.1 j))
  have hb := Finset.measurable_prod
    (f := fun e x => D.b x (D.U x) R.1 e (R.2.1 e)) Finset.univ
    (fun e _ => P.bonds R.1 e (R.2.1 e))
  exact (hs.mul hb).mul (P.trees R.1 R.2.1 R.2.2)

theorem Policy.predictor_measurable :
    Measurable (fun p : S × OriginalWholeTag944 m A B T => D.Q p.1 p.2) :=
  measurable_from_prod_countable fun R => measurable_pi_lambda _ (P.predictor R)

theorem Policy.joint_measurable : Measurable (wholeJointDensity D) := by
  let π : S × WholeSample m A B T K → S × OriginalWholeTag944 m A B T :=
    fun p => (p.1,p.2.1)
  have hπ : Measurable π := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hv : Measurable (fun p : S × WholeSample m A B T K => p.2.2) :=
    measurable_snd.comp measurable_snd
  exact ((P.weight_measurable.comp hπ).mul ((roster_continuous y).measurable.comp
    ((P.predictor_measurable.comp hπ).prodMk hv))).ennreal_ofReal

theorem Policy.kernel_unit (x : S) :
    (∫⁻ z, wholeJointDensity D (x,z) ∂wholeSampleMeasure m A B T K) = 1 :=
  whole_joint_unit D P.noise P.weight_positive P.joint_measurable x

#print axioms XuGap.Forward.roster_continuous
#print axioms XuGap.Forward.Policy
#print axioms XuGap.Forward.Policy.weight_positive
#print axioms XuGap.Forward.Policy.weight_measurable
#print axioms XuGap.Forward.Policy.predictor_measurable
#print axioms XuGap.Forward.Policy.joint_measurable
#print axioms XuGap.Forward.Policy.kernel_unit

end XuGap.Forward
