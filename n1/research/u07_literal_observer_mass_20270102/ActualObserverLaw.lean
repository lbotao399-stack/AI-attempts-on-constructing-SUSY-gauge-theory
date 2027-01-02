import n1.research.u07_literal_observer_mass_20270102.ActualObserverChain

/-! Literal reverse-tail law on the same actual finite GaugeChain.
The fixed-endpoint normalized column law is not the row digit law,
and no physical gauge probability is inferred. -/
noncomputable section
open scoped Matrix BigOperators
open Finset
namespace U07ActualObserverChain
open XuGap.ActualFiniteSU2OverlapU01
open U07NativeBinding U07ActualObserverCompose

/-! The COLUMN law has a special literal inverse: at fixed final
endpoint and all tails, the first digit and intermediate root at
each step are determined by the original actualChild inverse.
We keep this separate from the ROW law's free initial digits. -/

def TailRoster {n k : ℕ} : GaugeChain n k → Type
  | .nil _ => Unit
  | .step L J _ _ _ _ _ rest => StageBoxTail L J × TailRoster rest

@[implicit_reducible] def tailRosterFintype {n k : ℕ} (C : GaugeChain n k) : Fintype (TailRoster C) :=
  match C with
  | .nil _ => inferInstanceAs (Fintype Unit)
  | .step L J _ _ _ _ _ rest =>
      letI := tailRosterFintype rest
      inferInstanceAs (Fintype (StageBoxTail L J × TailRoster rest))

instance {n k : ℕ} (C : GaugeChain n k) : Fintype (TailRoster C) := tailRosterFintype C

theorem tailRosterNonempty {n k : ℕ} (C : GaugeChain n k) : Nonempty (TailRoster C) :=
  match C with
  | .nil _ => ⟨()⟩
  | .step L J _ hL _ _ _ rest =>
      letI := hL
      letI := tailRosterNonempty rest
      inferInstanceAs (Nonempty (StageBoxTail L J × TailRoster rest))

def extractTails {n k : ℕ} (C : GaugeChain n k) : Roster C → TailRoster C :=
  match C with
  | .nil _ => fun _ => ()
  | .step _ _ _ _ _ _ _ rest =>
      fun a => (a.1.2.1,extractTails rest a.2)

def validPath {n k : ℕ} (C : GaugeChain n k) : Site n → Site k → Roster C → Prop :=
  match C with
  | .nil _ => fun r z _ => r=z
  | @GaugeChain.step n _ L J _ hL hFine _ _ rest =>
      letI := hL
      letI := hFine
      fun r z a =>
        a.1.1 = actualChild n L (originalBoxOffset n L (J-2) a.1.2.1) (r,a.1.2.2) ∧
          validPath rest a.1.1 z a.2

def decodeColumn {n k : ℕ} (C : GaugeChain n k) : Site k → TailRoster C → Site n × Roster C :=
  match C with
  | .nil _ => fun z _ => (z,())
  | @GaugeChain.step n _ L J _ hL hFine _ _ rest =>
      letI := hL
      letI := hFine
      fun z q =>
        let a := decodeColumn rest z q.2
        let b := (actualChild n L (originalBoxOffset n L (J-2) q.1)).symm a.1
        (b.1, ((a.1,q.1,b.2),a.2))

theorem decodeColumn_extract {n k : ℕ} (C : GaugeChain n k) :
    ∀ (z : Site k) (q : TailRoster C),
      extractTails C (decodeColumn C z q).2 = q := by
  induction C with
  | nil =>
    intro z q
    cases q
    rfl
  | @step n k L J hJ hL hFine U w rest ih =>
    intro z q
    letI := hL
    letI := hFine
    rcases q with ⟨q₁,q₂⟩
    change (q₁,extractTails rest (decodeColumn rest z q₂).2) = (q₁,q₂)
    rw [ih]

theorem decodeColumn_valid {n k : ℕ} (C : GaugeChain n k) :
    ∀ (z : Site k) (q : TailRoster C),
      validPath C (decodeColumn C z q).1 z (decodeColumn C z q).2 := by
  induction C with
  | nil => intro z q; rfl
  | @step n k L J hJ hL hFine U w rest ih =>
    intro z q
    letI := hL
    letI := hFine
    let a := decodeColumn rest z q.2
    let e := actualChild n L (originalBoxOffset n L (J-2) q.1)
    change a.1 = e ((e.symm a.1).1,(e.symm a.1).2) ∧ validPath rest a.1 z a.2
    exact ⟨(e.apply_symm_apply a.1).symm,ih z q.2⟩

theorem decodeColumn_unique {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (z : Site k) (a : Roster C),
      validPath C r z a → decodeColumn C z (extractTails C a) = (r,a) := by
  induction C with
  | nil =>
    intro r z a h
    change r=z at h
    subst z
    cases a
    rfl
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r z a h
    letI := hL
    letI := hFine
    rcases a with ⟨⟨x,q,d⟩,a⟩
    let e := actualChild n L (originalBoxOffset n L (J-2) q)
    change x=e (r,d) ∧ validPath rest x z a at h
    have hv : e.symm x = (r,d) := by rw [h.1,e.symm_apply_apply]
    change ((e.symm (decodeColumn rest z (extractTails rest a)).1).1,
      (((decodeColumn rest z (extractTails rest a)).1,q,
        (e.symm (decodeColumn rest z (extractTails rest a)).1).2),
        (decodeColumn rest z (extractTails rest a)).2)) = (r,((x,q,d),a))
    rw [ih x z a h.2]
    change ((e.symm x).1,((x,q,(e.symm x).2),a)) = (r,((x,q,d),a))
    rw [hv]

/-- Exact actual reverse-tail bijection on the fixed fine endpoint.
No product of independently normalized gauge samples is introduced. -/
def columnTailEquiv {n k : ℕ} (C : GaugeChain n k) (z : Site k) :
    TailRoster C ≃ { b : Site n × Roster C // validPath C b.1 z b.2 } where
  toFun q := ⟨decodeColumn C z q,decodeColumn_valid C z q⟩
  invFun b := extractTails C b.val.2
  left_inv := decodeColumn_extract C z
  right_inv b := Subtype.ext (decodeColumn_unique C b.val.1 z b.val.2 b.property)

def tailProbability {n k : ℕ} : GaugeChain n k → ℝ
  | .nil _ => 1
  | .step L J _ _ _ _ _ rest =>
      (Fintype.card (StageBoxTail L J):ℝ)⁻¹ * tailProbability rest

theorem tailProbability_eq_card_inv {n k : ℕ} (C : GaugeChain n k) :
    tailProbability C = (Fintype.card (TailRoster C):ℝ)⁻¹ := by
  induction C with
  | nil => simp [tailProbability,TailRoster]
  | step L J hJ hL hFine U w rest ih =>
    letI := hL
    letI := tailRosterNonempty rest
    rw [tailProbability,ih]
    change (Fintype.card (StageBoxTail L J):ℝ)⁻¹ *
      (Fintype.card (TailRoster rest):ℝ)⁻¹ =
      (Fintype.card (StageBoxTail L J × TailRoster rest):ℝ)⁻¹
    have hprod : Fintype.card (StageBoxTail L J × TailRoster rest) =
        Fintype.card (StageBoxTail L J) * Fintype.card (TailRoster rest) :=
      Fintype.card_prod _ _
    rw [hprod,Nat.cast_mul,mul_inv_rev]
    ring

theorem valid_path_scaled_weight {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (z : Site k) (a : Roster C),
      validPath C r z a →
      (ratio C:ℝ)^4 * pathWeight C r z a = tailProbability C := by
  induction C with
  | nil =>
    intro r z a h
    change r=z at h
    simp [ratio,pathWeight,tailProbability,h]
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r z a h
    letI := hL
    letI := hFine
    change a.1.1 = actualChild n L (originalBoxOffset n L (J-2) a.1.2.1)
      (r,a.1.2.2) ∧ validPath rest a.1.1 z a.2 at h
    simp only [ratio,Nat.cast_mul,mul_pow,pathWeight,actualStepWeight,if_pos h.1,
      tailProbability]
    rw [← ih a.1.1 z a.2 h.2]
    have hL0 : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have hc : (Fintype.card (StageBoxTail L J):ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp [hL0,hc]

theorem invalid_path_weight_zero {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (z : Site k) (a : Roster C),
      ¬validPath C r z a → pathWeight C r z a = 0 := by
  induction C with
  | nil =>
    intro r z a h
    change r≠z at h
    simp [pathWeight,h]
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r z a h
    letI := hL
    letI := hFine
    change ¬(a.1.1 = actualChild n L (originalBoxOffset n L (J-2) a.1.2.1)
      (r,a.1.2.2) ∧ validPath rest a.1.1 z a.2) at h
    by_cases ha : a.1.1 = actualChild n L (originalBoxOffset n L (J-2) a.1.2.1)
      (r,a.1.2.2)
    · have hb : ¬validPath rest a.1.1 z a.2 := fun hb => h ⟨ha,hb⟩
      simp only [pathWeight,ih a.1.1 z a.2 hb,mul_zero]
    · simp [pathWeight,actualStepWeight,ha]

/-- Exact normalized column expectation of an arbitrary finite
observable on the original path roster, with the actual final endpoint
held. ONLY the remaining tails are uniform under this identity. -/
theorem literal_column_law {n k : ℕ} (C : GaugeChain n k) (z : Site k)
    (f : Site n → Roster C → ℝ) :
    (ratio C:ℝ)^4 * (∑ r, ∑ a : Roster C, pathWeight C r z a * f r a) =
      (Fintype.card (TailRoster C):ℝ)⁻¹ *
        ∑ q : TailRoster C, f (decodeColumn C z q).1 (decodeColumn C z q).2 := by
  classical
  calc
    _ = ∑ b : Site n × Roster C,
        ((ratio C:ℝ)^4 * pathWeight C b.1 z b.2) * f b.1 b.2 := by
      conv_rhs => rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum,mul_assoc]
    _ = ∑ b ∈ Finset.univ.filter (fun b : Site n × Roster C => validPath C b.1 z b.2),
          tailProbability C * f b.1 b.2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : validPath C b.1 z b.2
      · simp [h,valid_path_scaled_weight C b.1 z b.2 h]
      · simp [h,invalid_path_weight_zero C b.1 z b.2 h]
    _ = ∑ q : TailRoster C,
          tailProbability C * f (decodeColumn C z q).1 (decodeColumn C z q).2 := by
      symm
      apply Finset.sum_bij (fun q _ => decodeColumn C z q)
      · intro q hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,decodeColumn_valid C z q⟩
      · intro q₁ hq₁ q₂ hq₂ he
        have e := congrArg (fun b : Site n × Roster C => extractTails C b.2) he
        simpa only [decodeColumn_extract] using e
      · intro b hb
        exact ⟨extractTails C b.2,Finset.mem_univ _,
          decodeColumn_unique C b.1 z b.2 (Finset.mem_filter.mp hb).2⟩
      · intro q hq
        rfl
    _ = _ := by rw [tailProbability_eq_card_inv,Finset.mul_sum]


/-! ROW law: keep the designated first digit free, and recurse the
native bijection forward with the initial root held. -/
def RowRoster {n k : ℕ} : GaugeChain n k → Type
  | .nil _ => Unit
  | .step L J _ _ _ _ _ rest => (StageBoxTail L J × Site L) × RowRoster rest

@[implicit_reducible] def rowRosterFintype {n k : ℕ} (C : GaugeChain n k) : Fintype (RowRoster C) :=
  match C with
  | .nil _ => inferInstanceAs (Fintype Unit)
  | .step L J _ _ _ _ _ rest =>
      letI := rowRosterFintype rest
      inferInstanceAs (Fintype ((StageBoxTail L J × Site L) × RowRoster rest))

instance {n k : ℕ} (C : GaugeChain n k) : Fintype (RowRoster C) := rowRosterFintype C

def extractRow {n k : ℕ} (C : GaugeChain n k) : Roster C → RowRoster C :=
  match C with
  | .nil _ => fun _ => ()
  | .step _ _ _ _ _ _ _ rest => fun a => (a.1.2,extractRow rest a.2)

def decodeRow {n k : ℕ} (C : GaugeChain n k) : Site n → RowRoster C → Site k × Roster C :=
  match C with
  | .nil _ => fun r _ => (r,())
  | @GaugeChain.step n _ L J _ hL hFine _ _ rest =>
      letI := hL
      letI := hFine
      fun r q =>
        let x := actualChild n L (originalBoxOffset n L (J-2) q.1.1) (r,q.1.2)
        let a := decodeRow rest x q.2
        (a.1,((x,q.1),a.2))

theorem decodeRow_extract {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (q : RowRoster C),
      extractRow C (decodeRow C r q).2 = q := by
  induction C with
  | nil => intro r q; cases q; rfl
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r q
    letI := hL
    letI := hFine
    rcases q with ⟨q₁,q₂⟩
    let x := actualChild n L (originalBoxOffset n L (J-2) q₁.1) (r,q₁.2)
    change (q₁,extractRow rest (decodeRow rest x q₂).2) = (q₁,q₂)
    rw [ih]

theorem decodeRow_valid {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (q : RowRoster C),
      validPath C r (decodeRow C r q).1 (decodeRow C r q).2 := by
  induction C with
  | nil => intro r q; rfl
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r q
    letI := hL
    letI := hFine
    let x := actualChild n L (originalBoxOffset n L (J-2) q.1.1) (r,q.1.2)
    change x=x ∧ validPath rest x (decodeRow rest x q.2).1 (decodeRow rest x q.2).2
    exact ⟨rfl,ih x q.2⟩

theorem decodeRow_unique {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (z : Site k) (a : Roster C),
      validPath C r z a → decodeRow C r (extractRow C a) = (z,a) := by
  induction C with
  | nil =>
    intro r z a h
    change r=z at h
    subst z
    cases a
    rfl
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r z a h
    letI := hL
    letI := hFine
    rcases a with ⟨⟨x,q,d⟩,a⟩
    let y := actualChild n L (originalBoxOffset n L (J-2) q) (r,d)
    change x=y ∧ validPath rest x z a at h
    change ((decodeRow rest y (extractRow rest a)).1,
      ((y,q,d),(decodeRow rest y (extractRow rest a)).2)) = (z,((x,q,d),a))
    rw [← h.1,ih x z a h.2]

/-- Exact free-digit forward law for one actual initial root. -/
def rowDigitEquiv {n k : ℕ} (C : GaugeChain n k) (r : Site n) :
    RowRoster C ≃ { b : Site k × Roster C // validPath C r b.1 b.2 } where
  toFun q := ⟨decodeRow C r q,decodeRow_valid C r q⟩
  invFun b := extractRow C b.val.2
  left_inv := decodeRow_extract C r
  right_inv b := Subtype.ext (decodeRow_unique C r b.val.1 b.val.2 b.property)

theorem row_card_eq {n k : ℕ} (C : GaugeChain n k) :
    Fintype.card (RowRoster C) = (ratio C)^4 * Fintype.card (TailRoster C) := by
  induction C with
  | nil => simp [RowRoster,TailRoster,ratio]
  | step L J hJ hL hFine U w rest ih =>
    have hl : Fintype.card (Site L) = L^4 := by
      simp only [Site,Fintype.card_prod,Fintype.card_fin]
      ring
    change Fintype.card ((StageBoxTail L J × Site L) × RowRoster rest) =
      (L * ratio rest)^4 * Fintype.card (StageBoxTail L J × TailRoster rest)
    simp only [Fintype.card_prod,hl,ih,mul_pow]
    ring

theorem valid_path_row_weight {n k : ℕ} (C : GaugeChain n k)
    (r : Site n) (z : Site k) (a : Roster C) (hv : validPath C r z a) :
    pathWeight C r z a = (Fintype.card (RowRoster C):ℝ)⁻¹ := by
  letI := tailRosterNonempty C
  have h := valid_path_scaled_weight C r z a hv
  rw [tailProbability_eq_card_inv] at h
  have hr : (ratio C:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (ratio_pos C))
  have ht : (Fintype.card (TailRoster C):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 4 hr)
  rw [h,row_card_eq,Nat.cast_mul,Nat.cast_pow]
  field_simp [hr,ht]

theorem literal_row_law {n k : ℕ} (C : GaugeChain n k) (r : Site n)
    (f : Site k → Roster C → ℝ) :
    (∑ z, ∑ a : Roster C, pathWeight C r z a * f z a) =
      (Fintype.card (RowRoster C):ℝ)⁻¹ *
        ∑ q : RowRoster C, f (decodeRow C r q).1 (decodeRow C r q).2 := by
  classical
  calc
    _ = ∑ b : Site k × Roster C, pathWeight C r b.1 b.2 * f b.1 b.2 := by
      conv_rhs => rw [Fintype.sum_prod_type]
    _ = ∑ b ∈ Finset.univ.filter (fun b : Site k × Roster C => validPath C r b.1 b.2),
        (Fintype.card (RowRoster C):ℝ)⁻¹ * f b.1 b.2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : validPath C r b.1 b.2
      · simp [h,valid_path_row_weight C r b.1 b.2 h]
      · simp [h,invalid_path_weight_zero C r b.1 b.2 h]
    _ = ∑ q : RowRoster C, (Fintype.card (RowRoster C):ℝ)⁻¹ *
        f (decodeRow C r q).1 (decodeRow C r q).2 := by
      symm
      apply Finset.sum_bij (fun q _ => decodeRow C r q)
      · intro q hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,decodeRow_valid C r q⟩
      · intro q₁ hq₁ q₂ hq₂ he
        have e := congrArg (fun b : Site k × Roster C => extractRow C b.2) he
        simpa only [decodeRow_extract] using e
      · intro b hb
        exact ⟨extractRow C b.2,Finset.mem_univ _,
          decodeRow_unique C r b.1 b.2 (Finset.mem_filter.mp hb).2⟩
      · intro q hq
        rfl
    _ = _ := by rw [Finset.mul_sum]

#print axioms U07ActualObserverChain.decodeColumn_extract
#print axioms U07ActualObserverChain.decodeColumn_valid
#print axioms U07ActualObserverChain.decodeColumn_unique
#print axioms U07ActualObserverChain.columnTailEquiv
#print axioms U07ActualObserverChain.tailProbability_eq_card_inv
#print axioms U07ActualObserverChain.literal_column_law
#print axioms U07ActualObserverChain.valid_path_scaled_weight
#print axioms U07ActualObserverChain.invalid_path_weight_zero
#print axioms U07ActualObserverChain.decodeRow_extract
#print axioms U07ActualObserverChain.decodeRow_valid
#print axioms U07ActualObserverChain.decodeRow_unique
#print axioms U07ActualObserverChain.rowDigitEquiv
#print axioms U07ActualObserverChain.row_card_eq
#print axioms U07ActualObserverChain.valid_path_row_weight
#print axioms U07ActualObserverChain.literal_row_law
end U07ActualObserverChain
