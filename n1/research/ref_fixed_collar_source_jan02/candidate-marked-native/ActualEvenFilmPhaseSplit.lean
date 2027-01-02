import ActualEvenPhaseReceipts
import YM.CF.Beau.Pour
import ActualEvenReceiptAdd

/-!
Source candidate against #1639 assembled native port.
The native dependency closure is not available yet, so this file has not
been strictly replayed. No score or compiled receipt is asserted.

Cipher already is the supported even exterior algebra. Preserve every
physical PressB/ForceB field except quarter neutrality. The distinction
between the two even sectors uses signed tag number, not total degree.
-/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Scree.EvenSource
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset Cube SU Fock Lat Spire Scroll MeasureTheory Mesa ProbabilityTheory Peaks Drapes Rush Precision Tree Push.SectorMeasure Next.SectorChange Tulip Jet Tap Laic Dial Paige Vault Pec Skye Pastry Scree
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra


section Phase
variable {m : Type*} [LinearOrder m] [Fintype m]
lemma phaseMinus_paint (b r : Bool) (U : UNI m) (A : ribbon m) :
    phaseMinus (paintR b r U A) = paintR b r U (phaseMinus A) := by
  unfold phaseMinus
  rw [quarter_commutes_paint,map_smul,map_sub]

lemma phaseMinus_continuous : Continuous (phaseMinus (m:=m)) := by
  unfold phaseMinus
  exact continuous_const.smul (continuous_id.sub
    (paintR false false (Scree.phaseU m quarterRot)).toLinearMap.continuous_of_finiteDimensional)

lemma minus_coeff_selector (A : ribbon m) (K : Finset (LeanV m)) :
    crumb (phaseMinus A).val K =
      if phaseWeight quarterRot K ≠ 1 then crumb A.val K else 0 := by
  by_cases h : Even K.card
  · rcases even_weight_sign K h with hq | hq
    · rw [phaseMinus_removed A K hq,if_neg (not_not_intro hq)]
    · have hn : phaseWeight quarterRot K ≠ 1 := by rw [hq]; norm_num
      rw [if_pos hn,phaseMinus_kept A K hq]
  · have hK : K ∉ Wheat (univ : Finset (LeanV m)) := by simp [Wheat,h]
    rw [(fineShape A).door hK,(fineShape (phaseMinus A)).door hK]
    simp
end Phase
section Receipt
variable {n:Side}
lemma EvenPressB.projectCharged {p : RG.BudgetPoint} {X : Hub n} {F : InkD n}
    {h v : ℝ} (u : EvenPressB p X F h v) (hh : 0≤h) :
    EvenPressB p X (fun V=>phaseMinus (F V)) h v := by
  refine ⟨fun U V h=>congrArg phaseMinus (u.term U V h),
    fun V=>phaseMinus_local_support (F V) (u.fitted V),
    phaseMinus_continuous.measurable.comp u.measureV,?_ ,
    ?_⟩
  · intro V g
    rw [u.gaugeV,phaseMinus_paint]
  obtain ⟨b, hb, hw, hsum⟩ := u.worth
  let bp (K : Finset (Dwell n)) : ℝ :=
    if phaseWeight quarterRot K ≠ 1 then b K else 0
  refine ⟨bp,fun K=>by unfold bp; split <;> simp [hb K],?_ ,?_⟩
  · intro U hp K
    by_cases q:phaseWeight quarterRot K≠1
    · simpa only [bp,if_pos q,minus_coeff_selector] using hw U hp K
    · have hz : (fun x : tangD n=>crumb (phaseMinus (F (RG.increment U x))).val K) =
            fun _=>0 := by
          funext x
          rw [minus_coeff_selector,if_neg q]
      rw [hz,show bp K=0 from if_neg q]
      exact ⟨le_rfl,contDiffAt_const,fun j hj k hk=>by simp⟩
  apply le_trans _ hsum
  apply Finset.sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by unfold tariff; positivity)
  unfold bp
  split
  · rfl
  exact hb K

lemma EvenIncX.projectCharged {Q : Sweep n → Prop} {E : RegBudget n}
    {p : RG.BudgetPoint} {h d : ℝ} (u : EvenIncX Q E p h d) (hh : 0≤h) :
    EvenIncX Q (fun i V=>phaseMinus (E i V)) p h d := by
  obtain ⟨v,w,pv⟩ := u.weight
  refine ⟨⟨v,fun i=>EvenPressB.projectCharged (w i) hh,pv⟩,?_⟩
  intro s qs U hU i V
  rw [u.face s qs U hU i V,phaseMinus_paint]


/-- Gauge scalar Ionic is automatic for a purely charge-two source, because
the empty-mask coefficient vanishes identically, including off flat space. -/
lemma chargedIonic (P:RG.BudgetPoint) (L:ℕ) (E:RegBudget n) :
    Beau.Ionic P L (fun i V=>phaseMinus (E i V)) := by
  intro X hx hs
  have hz (V:Pane n) : Beau.pot ∅ (phaseMinus (E X V))=0 := by
    change crumb (phaseMinus (E X V)).val ∅=0
    rw [minus_crumb]
    simp [phaseWeight]
  refine ⟨hz 1,fun x y hx hy=>?_⟩
  have H : Beau.pot ∅ ∘ (fun V=>phaseMinus (E X V)) ∘ RG.increment 1 =
      (fun _=>0) := funext (fun z=>hz _)
  rw [H,iteratedFDeriv_const_of_ne (by omega : (2:ℕ)≠0)]
  rfl

/-- Exact complete regulated exponent split before kinetic subtraction. -/
lemma charged_bank_split (P:RG.BudgetPoint) (E:RegBudget n) (V:Pane n) :
    exponentL P E V =
      exponentL P (fun i W=>phasePlus (E i W)) V +
      exponentL P (fun i W=>phaseMinus (E i W)) V := by
  unfold exponentL numbE
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h:pingS P.threshold i.val.2 V
  · simp [Set.indicator_of_mem,h,phase_decompose]
  · simp [Set.indicator_of_notMem,h]
end Receipt
end YM.CF.Scree.EvenSource
