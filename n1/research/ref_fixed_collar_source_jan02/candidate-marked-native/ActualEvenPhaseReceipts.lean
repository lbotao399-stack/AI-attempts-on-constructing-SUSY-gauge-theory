import YM.CF.Scree.Brief
import YM.CF.Ione.Rake
import YM.CF.Vp929.Budget.Correction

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

def quarterRot : Rot := ⟨⟨Complex.I,by rw [Unitary.mem_iff]; simp⟩,Complex.I_pow_four⟩

def signedCharge (K : Finset (LeanV m)) : ℤ :=
  ∑ i ∈ K, if i.1 then 1 else -1

def phaseWeight (c : Rot) (K : Finset (LeanV m)) : ℂ :=
  ∏ i ∈ K, Urn.turn c i.1

lemma phaseWeight_insert (c : Rot) (K : Finset (LeanV m)) (i : LeanV m)
    (hi : i ∉ K) :
    phaseWeight c (insert i K) = Urn.turn c i.1 * phaseWeight c K := by
  unfold phaseWeight
  rw [Finset.prod_insert hi]

lemma phaseWeight_eq (c : Rot) (K : Finset (LeanV m)) :
    phaseWeight c K = Urn.turn c true ^ signedCharge K := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [phaseWeight,signedCharge]
  | insert i K hi ih =>
      rw [phaseWeight_insert c K i hi,ih]
      unfold signedCharge
      rw [Finset.sum_insert hi,zpow_add₀ (Urn.turn_ne c true),← Urn.turn_zpow]

-- This is the actual doubled-tag exterior monomial, not a new word model.
lemma phase_poke (c : Rot) (K : Finset (LeanV m)) :
    Urn.lotY false false (Scree.phaseU m c) (poke K) =
       phaseWeight c K • poke K := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      unfold phaseWeight
      rw [poke,Poly.tag_void,map_one,Finset.prod_empty,one_smul]
  | insert i K hi ih =>
      have htag : poke (insert i K) =
          Fock.parity i K • (Fock.put i * poke K) :=
        Poly.tag_any (cane (LeanV m)) K i hi
      rw [htag,Ione.G_lot,map_mul,Urn.turn_put,ih,
        smul_mul_smul_comm,phaseWeight_insert c K i hi]
      simp only [Bool.xor_false,Scroll.cSignX,smul_smul]
      rw [mul_comm (Fock.parity i K)]

lemma phase_crumb (c : Rot) (A : ribbon m) (K : Finset (LeanV m)) :
    crumb (paintR false false (Scree.phaseU m c) A).val K =
      phaseWeight c K * crumb A.val K := by
  classical
  change crumb (Urn.lotY false false (Scree.phaseU m c) A.val) K = _
  conv_lhs => rw [(fineShape A).allP]
  simp only [map_sum, Ione.G_lot, Bool.xor_false, Scroll.cSignX, phase_poke,
    smul_smul, crumb_sum, crumb_scale, chip]
  rw [Finset.sum_eq_single K]
  · simp [mul_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

def phasePlus (A : ribbon m) : ribbon m :=
  (1/2 : ℝ) • (A + paintR false false (Scree.phaseU m quarterRot) A)
def phaseMinus (A : ribbon m) : ribbon m :=
  (1/2 : ℝ) • (A - paintR false false (Scree.phaseU m quarterRot) A)

lemma phase_decompose (A : ribbon m) : phasePlus A + phaseMinus A = A := by
  unfold phasePlus phaseMinus
  module

lemma plus_crumb (A : ribbon m) (K : Finset (LeanV m)) :
    crumb (phasePlus A).val K =
      (1/2 : ℂ) * (1+phaseWeight quarterRot K) * crumb A.val K := by
  unfold phasePlus
  change crumb ((1/2 : ℝ) •
    (A.val + (paintR false false (Scree.phaseU m quarterRot) A).val)) K = _
  rw [crumb_scaleR,crumb_add,phase_crumb]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma minus_crumb (A : ribbon m) (K : Finset (LeanV m)) :
    crumb (phaseMinus A).val K =
      (1/2 : ℂ) * (1-phaseWeight quarterRot K) * crumb A.val K := by
  unfold phaseMinus
  change crumb ((1/2 : ℝ) •
    (A.val - (paintR false false (Scree.phaseU m quarterRot) A).val)) K = _
  rw [crumb_scaleR]
  have hs : crumb (A.val - (paintR false false (Scree.phaseU m quarterRot) A).val) K =
      crumb A.val K - crumb (paintR false false (Scree.phaseU m quarterRot) A).val K := rfl
  rw [hs,phase_crumb]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma quarterTurn_sq (b : Bool) : Urn.turn quarterRot b ^ 2 = -1 := by
  cases b <;> simp [Urn.turn,quarterRot,Complex.I_sq,pow_two,Complex.I_mul_I]

lemma even_weight_sq (K : Finset (LeanV m)) (h : Even K.card) :
    phaseWeight quarterRot K ^ 2 = 1 := by
  have hs : phaseWeight quarterRot K ^ 2 = (-1 : ℂ) ^ K.card := by
    induction K using Finset.induction_on with
    | empty => simp [phaseWeight]
    | insert i K hi ih =>
        rw [phaseWeight_insert quarterRot K i hi,mul_pow,quarterTurn_sq,ih,
          Finset.card_insert_of_notMem hi,pow_succ,mul_comm]
  obtain ⟨d,hd⟩ := h
  have he : K.card = 2*d := by omega
  rw [hs,he,pow_mul]
  norm_num

lemma even_weight_sign (K : Finset (LeanV m)) (h : Even K.card) :
    phaseWeight quarterRot K = 1 ∨ phaseWeight quarterRot K = -1 := by
  have hs := even_weight_sq K h
  have hz : (phaseWeight quarterRot K - 1) *
      (phaseWeight quarterRot K + 1) = 0 := by
    linear_combination hs
  rcases mul_eq_zero.mp hz with hz | hz
  · exact Or.inl (sub_eq_zero.mp hz)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hz)

lemma ribbon_ext_crumb {A B : ribbon m}
    (h : ∀ K : Finset (LeanV m), crumb A.val K = crumb B.val K) : A = B := by
  apply Subtype.ext
  rw [(fineShape A).allP,(fineShape B).allP]
  exact Finset.sum_congr rfl fun K _ => by rw [h K]

lemma quarterWeight_one_dvd (K : Finset (LeanV m))
    (h : phaseWeight quarterRot K = 1) : (4:ℤ) ∣ signedCharge K := by
  have hi : Complex.I ^ signedCharge K = 1 := by
    simpa [phaseWeight_eq,Urn.turn,quarterRot] using h
  let r : ℤ := signedCharge K % 4
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hr4 : r < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have he : signedCharge K = 4 * (signedCharge K / 4) + r := by
    unfold r
    omega
  rw [he,zpow_add₀ Complex.I_ne_zero,zpow_mul,
    show Complex.I ^ (4:ℤ) = 1 from by exact_mod_cast Complex.I_pow_four,
    one_zpow,one_mul] at hi
  have hz : r = 0 := by
    by_contra hne
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · rw [h1,zpow_one] at hi
      have := congrArg Complex.re hi
      norm_num at this
    · rw [h2,show Complex.I^(2:ℤ) = -1 from by exact_mod_cast Complex.I_sq] at hi
      norm_num at hi
    · rw [h3] at hi
      have hpow : Complex.I^(3:ℤ) = -Complex.I := by
        rw [show (3:ℤ)=2+1 by norm_num,zpow_add₀ Complex.I_ne_zero,zpow_one,
          show Complex.I^(2:ℤ) = -1 from by exact_mod_cast Complex.I_sq,neg_one_mul]
      rw [hpow] at hi
      have := congrArg Complex.re hi
      norm_num at this
  exact ⟨signedCharge K / 4,by rw [he,hz,add_zero]⟩

lemma weight_all_roots (c : Rot) (K : Finset (LeanV m))
    (h : phaseWeight quarterRot K = 1) : phaseWeight c K = 1 := by
  obtain ⟨k,hk⟩ := quarterWeight_one_dvd K h
  rw [phaseWeight_eq,hk,zpow_mul]
  have he : Urn.turn c true ^ (4:ℤ) = 1 := by
    rw [Urn.turn,if_pos rfl]
    exact_mod_cast c.property
  rw [he,one_zpow]

lemma phasePlus_kept (A : ribbon m) (K : Finset (LeanV m))
    (h : phaseWeight quarterRot K = 1) :
    crumb (phasePlus A).val K = crumb A.val K := by
  rw [plus_crumb,h]
  ring

lemma phasePlus_removed (A : ribbon m) (K : Finset (LeanV m))
    (h : phaseWeight quarterRot K = -1) :
    crumb (phasePlus A).val K = 0 := by
  rw [plus_crumb,h]
  ring

lemma phaseMinus_kept (A : ribbon m) (K : Finset (LeanV m))
    (h : phaseWeight quarterRot K = -1) :
    crumb (phaseMinus A).val K = crumb A.val K := by
  rw [minus_crumb,h]
  ring

lemma phaseMinus_removed (A : ribbon m) (K : Finset (LeanV m))
    (h : phaseWeight quarterRot K = 1) :
    crumb (phaseMinus A).val K = 0 := by
  rw [minus_crumb,h]
  ring

lemma phasePlus_neutral (A : ribbon m) : Neutral (phasePlus A) := by
  intro c
  apply ribbon_ext_crumb
  intro K
  rw [phase_crumb]
  by_cases h : Even K.card
  · rcases even_weight_sign K h with hq | hq
    · rw [weight_all_roots c K hq,one_mul]
    · rw [phasePlus_removed A K hq,mul_zero]
  · have hK : K ∉ Wheat (univ : Finset (LeanV m)) := by simp [Wheat,h]
    rw [(fineShape (phasePlus A)).door hK,mul_zero]

lemma phaseMinus_quarter (A : ribbon m) :
    paintR false false (Scree.phaseU m quarterRot) (phaseMinus A) = -phaseMinus A := by
  apply ribbon_ext_crumb
  intro K
  rw [phase_crumb]
  have hs : crumb (-phaseMinus A).val K = -crumb (phaseMinus A).val K := rfl
  rw [hs]
  by_cases h : Even K.card
  · rcases even_weight_sign K h with hq | hq
    · rw [phaseMinus_removed A K hq,mul_zero,neg_zero]
    · rw [hq,neg_one_mul]
  · have hK : K ∉ Wheat (univ : Finset (LeanV m)) := by simp [Wheat,h]
    rw [(fineShape (phaseMinus A)).door hK,mul_zero,neg_zero]

lemma phasePlus_local_support (A : ribbon m) {S : Finset (LeanV m)}
    (h : Flour S A.val) : Flour S (phasePlus A).val := by
  refine ⟨fun K => crumb (phasePlus A).val K,?_⟩
  rw [(fineShape (phasePlus A)).allP,← Finset.sum_subset (Finset.subset_univ (Wheat S))]
  intro K _ hK
  rw [plus_crumb,h.door hK,mul_zero,zero_smul]

lemma phaseMinus_local_support (A : ribbon m) {S : Finset (LeanV m)}
    (h : Flour S A.val) : Flour S (phaseMinus A).val := by
  refine ⟨fun K => crumb (phaseMinus A).val K,?_⟩
  rw [(fineShape (phaseMinus A)).allP,← Finset.sum_subset (Finset.subset_univ (Wheat S))]
  intro K _ hK
  rw [minus_crumb,h.door hK,mul_zero,zero_smul]

lemma exact_price_split (A : ribbon m) (K : Finset (LeanV m)) :
    ‖crumb (phasePlus A).val K‖ + ‖crumb (phaseMinus A).val K‖ =
      ‖crumb A.val K‖ := by
  by_cases h : Even K.card
  · rcases even_weight_sign K h with hq | hq
    · rw [phasePlus_kept A K hq,phaseMinus_removed A K hq,norm_zero,add_zero]
    · rw [phasePlus_removed A K hq,phaseMinus_kept A K hq,norm_zero,zero_add]
  · have hK : K ∉ Wheat (univ : Finset (LeanV m)) := by
      simp [Wheat,h]
    rw [(fineShape A).door hK,(fineShape (phasePlus A)).door hK,
      (fineShape (phaseMinus A)).door hK]
    simp
lemma plus_coeff_selector (A : ribbon m) (K : Finset (LeanV m)) :
    crumb (phasePlus A).val K =
      if phaseWeight quarterRot K = 1 then crumb A.val K else 0 := by
  by_cases h : Even K.card
  · rcases even_weight_sign K h with hq | hq
    · rw [phasePlus_kept A K hq,if_pos hq]
    · rw [phasePlus_removed A K hq,hq,if_neg (by norm_num)]
  · have hK : K ∉ Wheat (univ : Finset (LeanV m)) := by simp [Wheat,h]
    rw [(fineShape (phasePlus A)).door hK,(fineShape A).door hK]
    split <;> rfl

lemma phaseWeight_back (c : Rot) (K : Finset (LeanV m)) :
    phaseWeight (Urn.back c) K = star (phaseWeight c K) := by
  classical
  unfold phaseWeight
  induction K using Finset.induction_on with
  | empty => simp
  | insert i K hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,Urn.turn_back,ih,star_mul, mul_comm]

lemma quarter_back_same (A : ribbon m) :
    paintR false false (Scree.phaseU m (Urn.back quarterRot)) A =
      paintR false false (Scree.phaseU m quarterRot) A := by
  apply ribbon_ext_crumb
  intro K
  rw [phase_crumb,phase_crumb,phaseWeight_back]
  by_cases h : Even K.card
  · rcases even_weight_sign K h with hq | hq <;> rw [hq] <;> simp
  · have hK : K ∉ Wheat (univ : Finset (LeanV m)) := by simp [Wheat,h]
    rw [(fineShape A).door hK,mul_zero,mul_zero]

lemma quarter_whiten_back :
    Levier.whiten true (Scree.phaseU m (Urn.back quarterRot)) =
      Scree.phaseU m quarterRot := by
  apply Subtype.ext
  change cc ((star (quarterRot.val : ℂ)) • (1 : Op m)) =
    (quarterRot.val : ℂ) • (1 : Op m)
  rw [cc_smul,star_star]
  congr 1
  ext i j
  by_cases h:i=j
  · simp [cc,h,Matrix.one_apply]
  · simp [cc,h,Ne.symm h]

lemma quarter_commutes_paint (b r : Bool) (U : UNI m) (A : ribbon m) :
    paintR false false (Scree.phaseU m quarterRot) (paintR b r U A) =
      paintR b r U (paintR false false (Scree.phaseU m quarterRot) A) := by
  cases b
  · rw [Ione.hiB,Ione.hiB]
    simp [Levier.whiten, Scree.phaseU_comm]
  · calc
      _ = paintR true r U (paintR false false (Scree.phaseU m (Urn.back quarterRot)) A) := by
        rw [Ione.hiB,Ione.hiB,quarter_whiten_back]
        simp [Levier.whiten,Scree.phaseU_comm]
      _ = _ := by rw [quarter_back_same]

lemma phasePlus_paint (b r : Bool) (U : UNI m) (A : ribbon m) :
    phasePlus (paintR b r U A) = paintR b r U (phasePlus A) := by
  unfold phasePlus
  rw [quarter_commutes_paint,map_smul,map_add]

lemma phasePlus_continuous : Continuous (phasePlus (m:=m)) := by
  unfold phasePlus
  exact continuous_const.smul (continuous_id.add
    (paintR false false (Scree.phaseU m quarterRot)).toLinearMap.continuous_of_finiteDimensional)

end Phase

section Receipt
variable {n : Side}

/-- Exact original PressB minus only quarter-phase neutrality.
The codomain Cipher is already the even exterior algebra; no parity
axiom is added. Every physical guard, support and tariff stays. -/
structure EvenPressB (p : RG.BudgetPoint) (X : Hub n) (F : InkD n)
    (h v : ℝ) : Prop where
  term : LocalOn X.val.2 F
  fitted (V) : Flour (camp X.val.2) (F V).val
  measureV : Measurable F
  gaugeV (V : Pane n) (g : Seat n → E) :
    F (Lattice.gauge g V) = paintR false false (tradew n g) (F V)
  worth : ∃ b : Finset (Dwell n) → ℝ, (∀ i, 0 ≤ b i) ∧
    (∀ U, BedP p U F X b) ∧
    (∑ i : Finset (Dwell n), tariff p X.val.1 h i * b i) ≤ v

structure EvenForceB (p : RG.BudgetPoint) (X : Force n) (F : Copy n)
    (h v : ℝ) : Prop where
  values (V W : Pane n) (τ ν : Ids n) :
    Agrees X.val.1.val.2 V W → Set.EqOn τ ν X.val.1.val.2 →
    F (V,τ) = F (W,ν)
  fitted (x) : Flour (camp X.val.1.val.2) (F x).val
  flagsV : ¬ RG.inspected X.val.2 ⊆ X.val.1.val.2 → F=0
  measureV : Measurable F
  protect (x : Orbit n) : F x ≠ 0 → X.val.2 ⊆ RG.flags p.threshold x.1
  gaugeV (V : Pane n) (τ : Ids n) (g : Seat n → E) :
    F (Lattice.gauge g V,threadG g τ) = paintR false false (tradew n g) (F (V,τ))
  costP : ∃ b : Finset (Dwell n) → ℝ, (∀ i,0≤b i) ∧
    (∀ U : Orbit n, pingS p.threshold (X.val.1.val.2 \ X.val.2) U.1 →
      ∀ z : Finset (Dwell n),
      Signs p X.val.1.val.1
        (fun i => crumb (F (RG.increment U.1 (openG p X.val.2 i),U.2)).val z)
        (b z)) ∧
    (∑ i : Finset (Dwell n), tariff p X.val.1.val.1 h i * b i) ≤ v

structure EvenIncX (Q : Sweep n → Prop) (E : RegBudget n)
    (p : RG.BudgetPoint) (h δ : ℝ) : Prop where
  weight : ∃ v : Hub n → ℝ, (∀ x, EvenPressB p x (E x) h (v x)) ∧
    ∀ x : Seat n, (∑ i : Hub n, if x=i.val.1 then p.mass i.val.2 (v i) else 0) ≤ δ
  face (s : Sweep n) : Q s → ∀ U, JetS s.s s.charge (detX s.s) U →
    ∀ X : Hub n, ∀ V : Pane n,
      E (moveHub s X) (flashA s V) =
        paintR s.charge (detX s.s) (prepU (castX s) U (xtra s.charge) n) (E X V)

structure EvenDark (Q : Sweep n → Prop) (F : ForceBudget n)
    (p : RG.BudgetPoint) (h δ : ℝ) : Prop where
  weight : ∃ v : Force n → ℝ, (∀ x, EvenForceB p x (F x) h (v x)) ∧
    ∀ x : Seat n, (∑ i : Force n, if x∈i.val.1.val.2 then p.mass i.val.1.val.2 (v i) else 0) ≤ δ
  face (s : Sweep n) : Q s → ∀ U, JetS s.s s.charge (detX s.s) U →
    ∀ X : Force n, ∀ (V : Pane n) (τ : Ids n), Injective (priorP τ) →
      F (moveForce s X) (flashA s V,bun s τ) =
        paintR s.charge (detX s.s) (prepU (castX s) U (xtra s.charge) n) (F X (V,τ))

lemma EvenPressB.ofNeutral {p : RG.BudgetPoint} {X : Hub n} {F : InkD n}
    {h v : ℝ} (u : PressB p X F h v) : EvenPressB p X F h v :=
  ⟨u.term,u.fitted,u.measureV,u.gaugeV,u.worth⟩

lemma EvenPressB.toNeutral {p : RG.BudgetPoint} {X : Hub n} {F : InkD n}
    {h v : ℝ} (u : EvenPressB p X F h v) (q : ∀ V, Neutral (F V)) :
    PressB p X F h v :=
  ⟨u.term,u.fitted,u.measureV,u.gaugeV,q,u.worth⟩

lemma EvenForceB.ofNeutral {p : RG.BudgetPoint} {X : Force n} {F : Copy n}
    {h v : ℝ} (u : ForceB p X F h v) : EvenForceB p X F h v :=
  ⟨u.values,u.fitted,u.flagsV,u.measureV,u.protect,u.gaugeV,u.costP⟩

lemma EvenForceB.toNeutral {p : RG.BudgetPoint} {X : Force n} {F : Copy n}
    {h v : ℝ} (u : EvenForceB p X F h v) (q : ∀ V, Neutral (F V)) :
    ForceB p X F h v :=
  ⟨u.values,u.fitted,u.flagsV,u.measureV,u.protect,u.gaugeV,q,u.costP⟩

lemma EvenIncX.ofNeutral {Q : Sweep n → Prop} {E : RegBudget n}
    {p : RG.BudgetPoint} {h d : ℝ} (u : IncX Q E p h d) :
    EvenIncX Q E p h d := by
  obtain ⟨v,w,pv⟩ := u.weight
  exact ⟨⟨v,fun x => EvenPressB.ofNeutral (w x),pv⟩,u.face⟩

lemma EvenDark.ofNeutral {Q : Sweep n → Prop} {F : ForceBudget n}
    {p : RG.BudgetPoint} {h d : ℝ} (u : Dark Q F p h d) :
    EvenDark Q F p h d := by
  obtain ⟨v,w,pv⟩ := u.weight
  exact ⟨⟨v,fun x => EvenForceB.ofNeutral (w x),pv⟩,u.face⟩

/-- The Neutral component is a genuine old PressB on the same support
and with the same or smaller root price. The discarded charged part is
still available as phaseMinus and is not identified with zero. -/
lemma EvenPressB.projectNeutral {p : RG.BudgetPoint} {X : Hub n} {F : InkD n}
    {h v : ℝ} (u : EvenPressB p X F h v) (hh : 0≤h) :
    PressB p X (fun V=>phasePlus (F V)) h v := by
  refine ⟨fun U V h=>congrArg phasePlus (u.term U V h),
    fun V=>phasePlus_local_support (F V) (u.fitted V),
    phasePlus_continuous.measurable.comp u.measureV,?_ ,
    fun V=>phasePlus_neutral (F V),?_⟩
  · intro V g
    rw [u.gaugeV,phasePlus_paint]
  obtain ⟨b, hb, hw, hsum⟩ := u.worth
  let bp (K : Finset (Dwell n)) : ℝ :=
    if phaseWeight quarterRot K = 1 then b K else 0
  refine ⟨bp,fun K=>by unfold bp; split <;> simp [hb K],?_ ,?_⟩
  · intro U hp K
    by_cases q:phaseWeight quarterRot K=1
    · simpa only [bp,if_pos q,plus_coeff_selector] using hw U hp K
    · have hz : (fun x : tangD n=>crumb (phasePlus (F (RG.increment U x))).val K) =
            fun _=>0 := by
          funext x
          rw [plus_coeff_selector,if_neg q]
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

lemma EvenForceB.projectNeutral {p : RG.BudgetPoint} {X : Force n} {F : Copy n}
    {h v : ℝ} (u : EvenForceB p X F h v) (hh : 0≤h) :
    ForceB p X (fun V=>phasePlus (F V)) h v := by
  refine ⟨fun V W τ ν a b=>congrArg phasePlus (u.values V W τ ν a b),
    fun V=>phasePlus_local_support (F V) (u.fitted V),?_ ,
    phasePlus_continuous.measurable.comp u.measureV,?_ ,?_ ,
    fun V=>phasePlus_neutral (F V),?_⟩
  · intro q
    rw [u.flagsV q]
    funext V
    simp [phasePlus]
  · intro V hv
    apply u.protect V
    intro hz
    apply hv
    simp [hz,phasePlus]
  · intro V τ g
    rw [u.gaugeV,phasePlus_paint]
  obtain ⟨b,hb,hw,hsum⟩ := u.costP
  let bp (K : Finset (Dwell n)) : ℝ :=
    if phaseWeight quarterRot K = 1 then b K else 0
  refine ⟨bp,fun K=>by unfold bp; split <;> simp [hb K],?_ ,?_⟩
  · intro U hp K
    by_cases q:phaseWeight quarterRot K=1
    · simpa only [bp,if_pos q,plus_coeff_selector] using hw U hp K
    · have hz : (fun x : tangD n=>crumb (phasePlus
          (F (RG.increment U.1 (openG p X.val.2 x),U.2))).val K) =
            fun _=>0 := by
          funext x
          rw [plus_coeff_selector,if_neg q]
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

lemma EvenIncX.projectNeutral {Q : Sweep n → Prop} {E : RegBudget n}
    {p : RG.BudgetPoint} {h d : ℝ} (u : EvenIncX Q E p h d) (hh : 0≤h) :
    IncX Q (fun i V=>phasePlus (E i V)) p h d := by
  obtain ⟨v,w,pv⟩ := u.weight
  refine ⟨⟨v,fun i=>EvenPressB.projectNeutral (w i) hh,pv⟩,?_⟩
  intro s qs U hU i V
  rw [u.face s qs U hU i V,phasePlus_paint]

lemma EvenDark.projectNeutral {Q : Sweep n → Prop} {F : ForceBudget n}
    {p : RG.BudgetPoint} {h d : ℝ} (u : EvenDark Q F p h d) (hh : 0≤h) :
    Dark Q (fun i V=>phasePlus (F i V)) p h d := by
  obtain ⟨v,w,pv⟩ := u.weight
  refine ⟨⟨v,fun i=>EvenForceB.projectNeutral (w i) hh,pv⟩,?_⟩
  intro s qs U hU i V τ hτ
  rw [u.face s qs U hU i V τ hτ,phasePlus_paint]

end Receipt
section Receiver
open Ione Beau Haro Cascade Hake Py Palot Oath
open Eire Feu PhysicalNext.JointLoad.Heir AnalyticBridge.VerifiedReset
open RG

/-- Intrinsically even source: physical regular/force arrays unchanged. -/
structure EvenCost {s : Side} (p : BudgetPoint) (h a : ℝ)
    (F : RegBudget s × ForceBudget s) : Prop where
  inc : EvenIncX Ione.Utrue F.1 p h a
  dark : EvenDark Ione.Utrue F.2 p h a

structure EvenCharged {s : Side} (p : BudgetPoint) (I : Interest s)
    (j L : ℕ) (h a : ℝ) (F : RegBudget s × ForceBudget s) : Prop
    extends EvenCost p h a F where
  dawn : Ionic p L F.1
  warp : Sour.BondL.mintv (treeΘ p L) j I.M F.1

lemma EvenCharged.ofNeutral {s : Side} {p : BudgetPoint} {I : Interest s}
    {j L : ℕ} {h a : ℝ} {F : RegBudget s × ForceBudget s}
    (u : Py.Rate.Charged p I j L h a F) :
    EvenCharged p I j L h a F :=
  ⟨⟨EvenIncX.ofNeutral u.inc,EvenDark.ofNeutral u.dark⟩,u.dawn,u.warp⟩

section ScalarReceiver
variable {n : Side} {p : RG.BudgetPoint} {X : Hub n}
variable {F : InkD n} {h v : ℝ}

/-- Taxi.eraF uses only the original coefficientwise tariff, not numberV. -/
lemma EvenPressB.scalarSigns (u : EvenPressB p X F h v) (hh : 0≤h) (V : Pane n)
    (t : pingS p.threshold X.val.2 V) :
    Signs p X.val.1 ((Taxi.lifeH F) ∘ RG.increment V) v := by
  obtain ⟨g,hg,w,pv⟩ := u.worth
  let a := w V t ∅
  apply Prism.high a
  calc
    g ∅ = tariff p X.val.1 h ∅ * g ∅ := by simp [tariff,endL]
    _ ≤ v := (single_le_sum (fun i _ =>
      mul_nonneg (show 0≤tariff p X.val.1 h i by
        unfold tariff
        positivity) (hg i)) (mem_univ _)).trans pv

/-- The exact scalar Acceptance field is unaffected by even charged terms.
This is the original Beau.root_t proof, with the new receipt type. -/
lemma EvenPressB.rootAcceptance {B : Finset (Dwell n) → ℝ}
    (u : EvenPressB p X F h v) (w : ∀ U, BedP p U F X B)
    (q : Beau.spark X.val.1 F) :
    Siete.Acceptance p X.val.2 X.val.1 (fun V => crumb (F V).val ∅) (B ∅) :=
  ⟨fun U l=>w U l ∅, X.property,q.1,q.2,
    fun i j e=>congrArg (Beau.pot ∅) (u.term i j e),
    fun x g=> Eq.trans (congrArg (Beau.pot ∅) (u.gaugeV _ _)) (Pastry.center_b ..),
    (Beau.pot ∅).continuous.measurable.comp u.measureV⟩
end ScalarReceiver

section Tact
open YM.CF.Py
variable {N P B : Side}

/-- Actual Tact's fields from Muse/Athos, with only its PressB field widened.
The same physical scalar Acceptance, owner prices and support remain. -/
structure EvenTact (G : Ratio (mid N B) (mid P B))
    (S : StepData (Domain N B) (Domain P B)) (Y : GramM (mid P B))
    (v w : ℝ) (Z : Roc (mid P B) → ℝ) : Prop where
  lightsP : 0 ≤ Z
  power (i : Roc (mid P B)) :
    EvenPressB Y.p i.1 (actionZ Y i) v (Z i)
  beacon : ∃ P₀ : Roc (mid P B) → Raid (Dwell (mid P B)),
    (∀ i : Roc (mid P B),
      (∀ U, BedP Y.p U (actionZ Y i) i.1 (P₀ i)) ∧
      (∀ k, 0≤P₀ i k) ∧
      (∑ i' : Finset (Dwell (mid P B)), tariff Y.p i.1.val.1 v i' * P₀ i i') ≤ Z i) ∧
    (∀ i : Roc (mid P B), Short S Y.p i.1.val.2 →
      Siete.Acceptance Y.p i.1.val.2 i.1.val.1
        (fun V => crumb (actionZ Y i V).val ∅) (P₀ i ∅))
  dose : 0 ≤ w
  pay (x : Site (Domain P B)) :
    (∑ i : Roc (mid P B) with i.1.val.1=x, Y.p.mass i.1.val.2 (Z i)) ≤ w

lemma EvenTact.ofNeutral {G : Ratio (mid N B) (mid P B)}
    {S : StepData (Domain N B) (Domain P B)} {Y : GramM (mid P B)}
    {v w : ℝ} {Z : Roc (mid P B) → ℝ} (u : Tact G S Y v w Z) :
    EvenTact G S Y v w Z :=
  ⟨u.lightsP,fun i=>EvenPressB.ofNeutral (u.power i),u.beacon,u.dose,u.pay⟩

/-- Actual full translation-covariant even bank, same regular and force
price as Bloom/Apse.Laurel, same mixed wave test, zero slip. -/
structure EvenLaurel (Y : GramM (mid P B)) (K : ℕ)
    (w v f : ℝ) (L : ℕ) : Prop where
  buoy : EvenIncX Ione.Utrue Y.F Y.p w v
  tone : Y.slip=0
  nite : EvenDark Ione.Utrue Y.K Y.p w f
  dawn : Ionic Y.p L Y.F
  warp : Sour.BondL.mintv (treeΘ Y.p L) K Y.J.M Y.F

section LaurelProducer
open AnalyticBridge.VerifiedReset
variable {S : StepData (Domain N B) (Domain P B)}
variable {G : Ratio (mid N B) (mid P B)}
variable {Y : GramM (mid P B)} {j L : ℕ} {w v f : ℝ}
variable (u : EvenLaurel Y j w v f L)

lemma EvenLaurel.pant : Pant_W (N:=P) Y := by
  intro s
  refine ⟨fun U V=>?_,fun U V=>?_,fun U W V p=>?_⟩
  · exact u.buoy.face s trivial _ (spinZ ..) U V
  · rw [u.tone]
    change (0:Cipher _) = suit_Y s 0
    exact (map_zero _).symm
  · exact u.nite.face s trivial _ (spinZ ..) U V W p

lemma EvenIncX.cred {n : Side} {F : RegBudget n} {p : BudgetPoint}
    {w v : ℝ} (u : EvenIncX Ione.Utrue F p w v)
    (Z : Finset (Hub n)) : Haro.Cred F Z := by
  intro k U g x hx
  have ht := u.face k trivial _ g x 1
  rwa [Facet.glacial] at ht

/-- The old BeaconP sees only the mixed two-leg StackL in its warp;
    it is genuinely supplied by the even bank with the same signed sweep. -/
lemma EvenLaurel.beacon (hQ : S.patch.L.val=L) :
    BeaconP (K:=j) Y S := by
  have ht : dawn_D S Y.p = treeΘ Y.p L := by
    rw [←hQ]
    ext i
    simp [dawn_D,treeΘ,Short,Pave]
  have hw : clan_X true Y=Y.F := by funext; unfold clan_X actionZ; rfl
  have hx : clan_X false Y=0 := by funext; unfold clan_X actionZ; rw [u.tone]; rfl
  refine ⟨ht.symm ▸ plea _ _ _,fun i=>?_,fun i=>?_⟩
  · cases i
    · rw [hx]
      intro k U v i j
      exact (map_zero _).symm
    rw [hw]
    exact EvenIncX.cred u.buoy _
  · cases i
    · rw [hx]
      have hz : StackL (0:RegBudget (mid P B)) (dawn_D S Y.p)=0 := by
        apply Finset.sum_eq_zero
        intro i p
        ext a b
        unfold orbitPH
        rw [Matrix.of_apply,Prism.port_eq]
        split
        · rfl
        simp [Pastry.crumb]
      rw [hz]
      have hzero : Haro.heroP (0:Op (Single (mid P B)))=0 := by
        unfold heroP Haro.loft Haro.tapH matPH
        funext p
        apply sum_eq_zero
        intro i _
        simp [Scroll.tap]
      rw [hzero]
      have ht0 : Tap.potion j Y.J.M 0=0 := by ext; simp [Tap.potion]
      rw [ht0]
      exact ⟨rfl,fun i=>hasDerivAt_const ..⟩
    rw [hw,ht]
    exact u.warp

/-- Exact fieldwise Tact producer, copying the original actual ordinary
root price and scalar Acceptance path. No charged scalar or mixed test
has been substituted; actual Short/nonwrapping guard stays. -/
lemma EvenLaurel.drift_t (hQ : S.patch.L.val=L)
    (hw : 0≤w) (D : ℝ) (hv : v≤D) {x : ℝ}
    (ht : Y.p.B≤2*radiusB x)
    (hp : 100*(1+radiusB x)≤(Domain N B).val) :
    ∃ Z : Roc (mid P B) → ℝ, EvenTact G S Y w D Z := by
  obtain ⟨A,uA,tA⟩ := u.buoy.weight
  let I := Roc (mid P B)
  let Z (i : I) := if i.2 then A i.1 else 0
  have h (i : I) : EvenPressB Y.p i.1 (actionZ Y i) w (Z i) := by
    unfold actionZ Z
    split
    · exact uA _
    · rw [u.tone]
      exact EvenPressB.ofNeutral (Vale.rinse _ _ _)
  choose T P' t s using fun i => (h i).worth
  have he (i : I) : 0 ≤ Z i :=
    ((h i).scalarSigns hw 1 (ping_f Y.p _)).grade
  have hi (i : Skye.Seat (mid P B)) :
      (∑ x : I with x.1.val.1=i,Y.p.mass x.1.val.2 (Z x)) ≤ v := by
    apply le_of_eq_of_le _ (tA i)
    rw [sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    rw [Fintype.sum_bool]
    unfold Z
    by_cases m : i=b.val.1 <;> simp [BudgetPoint.mass,m,Eq.comm (b:=i)]
  have hy : 0≤v := by
    refine le_trans ?_ (hi 0)
    exact sum_nonneg fun i _=>mul_nonneg (Real.exp_pos _).le (he i)
  refine ⟨Z,he,h,⟨T,fun i=>⟨t i,P' i,s i⟩,?_⟩,hy.trans hv,
    fun i=>(hi i).trans hv⟩
  intro i p
  have hpV : Nonwrapping i.1.val.2 i.1.val.1 :=
    short_nonwrap p ht hp i.1.property
  apply EvenPressB.rootAcceptance (h i) (fun U=>t i U)
  unfold actionZ
  split
  · exact u.dawn _ hpV (hQ ▸ p)
  rw [u.tone]
  exact Beau.none_q _

end LaurelProducer
end Tact
end Receiver
end YM.CF.Scree.EvenSource
