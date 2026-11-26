-- SPDX-License-Identifier: Apache-2.0
import OctoberAxialHaar
import YM.Next.RANK.Determinant
import Lean

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Rank
open YM YM.Lattice YM.Wilson YM.RG YM.Next.Rank MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal
variable {G : Gauge} {n : Side} {R : Rep G n} {σ A Λ δ w : ℝ}

/-- Keep the actual Haar mass of every free link of the axial tree. The test
radius is independent of beta and the only sign condition on beta is nonnegativity. -/
theorem vacuum_shell (law : R.Lawful σ A Λ δ w) (nonnegative : ∀ U, 0≤R.eval U)
    (beta : 0≤R.beta) {r : ℝ} (positive : 0<r) (safe : r≤R.p.threshold) :
    Real.exp (R.scalar-(Fintype.card (Site n):ℝ)*(R.exCost A Λ δ+R.beta*baseBudget R.clip A r)) *
      (G.probHaar.real (G.shell (r/4)))^(3*Fintype.card (Site n)+1) ≤
      ∫ U,R.eval U ∂prior G n := by
  classical
  let T := YM.Next.Rank.Axial.axle n
  let K := Set.pi Set.univ fun _ : T.Free => G.shell (r/4)
  let D := R.scalar-(Fintype.card (Site n):ℝ)*(R.exCost A Λ δ+R.beta*baseBudget R.clip A r)
  have meas : MeasurableSet K := MeasurableSet.univ_pi fun _ => G.shell_meas _
  have mass : (T.order G).real K=(G.probHaar.real (G.shell (r/4)))^(3*Fintype.card (Site n)+1) := by
    unfold K Tree.Forest.order
    rw [measureReal_def,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
      show Fintype.card T.Free=3*Fintype.card (Site n)+1 from YM.Next.Rank.Axial.free_count n, ENNReal.toReal_pow]
    rfl
  have lower (S) (inside : S∈K) : Real.exp D≤R.eval (T.drape S) := by
    have calm : T.drape S∈RG.calm G n r := by
      intro i _
      change G.chord (T.drape S i)≤r/4
      by_cases member : i∈T.trunks
      · rw [show T.drape S i=1 from T.on_tree S ⟨i,member⟩,G.chord_one]; positivity
      rw [show T.drape S i=S ⟨i,member⟩ from T.off_tree S ⟨i,member⟩]
      exact inside ⟨i,member⟩ (Set.mem_univ _)
    rw [Rep.eval,Activities.gas_one _ _ (RG.voids calm safe),mul_one]
    exact Real.exp_monotone (R.exponent_lo law beta r positive safe calm)
  have finite : Integrable (fun S => R.eval (T.drape S)) (T.order G) := by
    obtain ⟨C,bound⟩ := (R.envelope law).cost
    exact Integrable.of_bound ((R.envelope law).meas.comp T.continuous_drape.measurable).aestronglyMeasurable C
      (Eventually.of_forall fun S => bound _)
  rw [T.pack R.eval ((R.envelope law).integrable _) (fun k _ => YM.Next.Rank.gauge_eval law k), ← mass]
  change Real.exp D*(T.order G).real K ≤ _
  have indicator : ∫ S, K.indicator (fun _ => Real.exp D) S ∂T.order G=(T.order G).real K*Real.exp D := by
    rw [integral_indicator meas,setIntegral_const]; rfl
  rw [mul_comm,← indicator]
  apply integral_mono ((integrable_const _).indicator meas) finite
  intro S
  by_cases inside : S∈K
  · rw [Set.indicator_of_mem inside]; exact lower _ inside
  rw [Set.indicator_of_notMem inside]; exact nonnegative _

theorem vacuum_bound (h : R.Lawful σ A Λ δ w) (O : HaarBudget G) (hn : ∀ U,0≤R.eval U)
    {g : ℝ} (hg : 0<g) (hr : g≤R.p.threshold) (hy : R.beta*g^2=1) :
    Real.exp (R.scalar-(Fintype.card (Site n):ℝ)*(R.exCost A Λ δ+R.beta*baseBudget R.clip A g)) *
      (O.small*g^G.lieDim)^(3*Fintype.card (Site n)+1) ≤ ∫ U,R.eval U∂prior G n := by
  have beta : 0≤R.beta := by
    rw [show R.beta=1/g^2 from (eq_div_iff (pow_ne_zero _ hg.ne')).mpr hy]; positivity
  refine le_trans ?_ (vacuum_shell h hn beta hg hr)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg O.positive.le (by positivity))
    (O.low g hg (hr.trans R.p.threshold_le)) _) (Real.exp_pos _).le

/-- A nonnegative exterior factor independent of the swept link coordinates
survives the exact charged-face integration. -/
theorem numerator_chord (law : R.Lawful σ A Λ δ w) (side : 1<n.val) {g X z : ℝ}
    (hg : 0<g) (safe : g≤R.p.threshold) (scale : R.beta*g^2=1) (F : Config G n → ℂ)
    (finite : Integrable F (prior G n)) (hz : 0≤z) (q : Config G n → ℝ) (contQ : Continuous q)
    (positiveQ : ∀ U,0≤q U)
    (outside : ∀ e : ↥(YM.Next.Rank.Axial.swept n), ∀ U u, q (Function.update U e.val u)=q U)
    (bound : ∀ U,z*‖F U‖≤Real.exp (R.exponent U+(Fintype.card (Site n):ℝ)*X)*q U) :
    z*‖∫ U,F U ∂prior G n‖ ≤
      Real.exp (R.scalar+(Fintype.card (Site n):ℝ)*(R.exCost A Λ δ+Fintype.card PlaqAxes+X)) *
      ((∫ u,Real.exp (-(G.chord u/(g/strength R.clip))) ∂G.probHaar)^(3*Fintype.card (Site n)-3)*
        ∫ U,q U ∂prior G n) := by
  classical
  let j u := Real.exp (-(G.chord u/(g/strength R.clip)))
  let D := R.scalar+(Fintype.card (Site n):ℝ)*(R.exCost A Λ δ+Fintype.card PlaqAxes+X)
  have width : 0<g/strength R.clip := div_pos hg (strength_pos _)
  have values (u) : j u∈Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (G.chord_nonneg _) width.le))⟩
  have smooth : Continuous j := by unfold j; fun_prop
  haveI : IsFiniteMeasureOnCompacts (prior G n) := ⟨fun {_} _ => measure_lt_top _ _⟩
  let J (U : Config G n) := (∏ p : Face (Per n), j (faceValue U p))*q U
  have intJ : Integrable J (prior G n) :=
    ((continuous_finsetProd _ fun i _ => smooth.comp (continuous_travel _ _)).mul contQ
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have price (U : Config G n) : Real.exp (R.exponent U+(Fintype.card (Site n):ℝ)*X) ≤
      Real.exp D * ∏ p : Face (Per n), j (faceValue U p) := by
    unfold j
    rw [← Real.exp_sum,← Real.exp_add,Finset.sum_neg_distrib]; apply Real.exp_monotone
    dsimp only [D]; linarith only [YM.Next.Rank.exponent_retains law hg safe scale U]
  have charged := OctoberRecovery.Axial.weighted_elimination side (fun _ => j) (fun _ => smooth)
    (fun _ => values) Finset.univ q contQ positiveQ (fun e _ => outside e)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_coe,YM.Next.Rank.Axial.swept_count] at charged
  calc
    _ ≤ z*(∫ U,‖F U‖ ∂prior G n) := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hz
    _ = ∫ U,z*‖F U‖ ∂prior G n := (integral_const_mul _ _).symm
    _ ≤ ∫ U,Real.exp D*J U ∂prior G n := by
      apply integral_mono (finite.norm.const_mul _) (intJ.const_mul _)
      intro U
      exact (bound U).trans ((mul_le_mul_of_nonneg_right (price U) (positiveQ U)).trans_eq (mul_assoc ..))
    _ = Real.exp D * ∫ U,J U ∂prior G n := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left charged (Real.exp_pos _).le

theorem numerator (h : R.Lawful σ A Λ δ w) (O : HaarBudget G) (hn : 1<n.val) {g X z : ℝ}
    (hg : 0<g) (he : g≤R.p.threshold) (hm : R.beta*g^2=1)
    (F : Config G n → ℂ) (hI : Integrable F (prior G n)) (hz : 0≤z)
    (H : ∀ U,z*‖F U‖≤Real.exp (R.exponent U+(Fintype.card (Site n):ℝ)*X)) :
    z*‖∫ U,F U ∂prior G n‖ ≤
      Real.exp (R.scalar+(Fintype.card (Site n):ℝ)*(R.exCost A Λ δ+Fintype.card PlaqAxes+X)) *
      (O.big*(g/strength R.clip)^G.lieDim)^(3*Fintype.card (Site n)-3) := by
  have q := numerator_chord h hn hg he hm F hI hz (fun _ => 1) continuous_const (fun _ => zero_le_one)
    (fun _ _ _ => rfl) (fun U => by simpa using H U)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at q
  apply q.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun u => (Real.exp_pos _).le)
    (O.high _ (div_pos hg (strength_pos _))) _) (Real.exp_pos _).le

end OctoberRecovery.Rank
#print axioms OctoberRecovery.Rank.vacuum_shell
#print axioms OctoberRecovery.Rank.vacuum_bound
#print axioms OctoberRecovery.Rank.numerator_chord
#print axioms OctoberRecovery.Rank.numerator

open Lean Elab Command in
run_cmd do
  for (original,alternative) in [(``YM.Next.Rank.vacuum_bound, ``OctoberRecovery.Rank.vacuum_bound),
                                (``YM.Next.Rank.numerator, ``OctoberRecovery.Rank.numerator)] do
    let left := (← getConstInfo original).type
    let right := (← getConstInfo alternative).type
    unless ← liftTermElabM <| Meta.isDefEq left right do throwError "Different types for {original}"
    let rec binders (e : Expr) : List BinderInfo :=
      match e with
      | .forallE _ _ body bi => bi::binders body
      | _ => []
    unless binders left == binders right do throwError "Different implicit binder placement for {original}"
    logInfo m!"EXACT_ORIGINAL_TYPE_AND_BINDERS {original} {binders left |>.length}"
