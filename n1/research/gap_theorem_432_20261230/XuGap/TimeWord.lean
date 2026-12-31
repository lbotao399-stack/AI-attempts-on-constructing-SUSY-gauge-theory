import XuGap.EnergyEndpoint
import XuGap.LocalSmear

/-!
# Arbitrary finite words at separated spatial sites

The fixed time window is chosen inside the spacelike margin. Use
graded locality only on compactly supported tests in this window.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : EnergyPieces D H}

def gradePhase (i j : Bool) : ℂ := if i && j then -1 else 1

structure SeparatedFields (ι : Type*) (E : EnergyPieces D H) (m : ℕ)
    (C : ℝ) (b : ContDiffBump (0 : ℝ)) where
  field : ι → TimeField E m C
  odd : ι → Bool
  spectral : ∀ i, (field i).Spectral
  commute : ∀ i j, i ≠ j → ∀ f g : TimeTest,
    (∀ t, b.rOut ≤ |t| → f t = 0) → (∀ t, b.rOut ≤ |t| → g t = 0) →
    (field i).smear f * (field j).smear g =
      gradePhase (odd i) (odd j) • ((field j).smear g * (field i).smear f)

variable {ι : Type*} {m : ℕ} {C : ℝ} {b : ContDiffBump (0 : ℝ)}
    (T : SeparatedFields ι E m C b)

def SeparatedFields.word (f : TimeTest) (l : List ι) : ℝ → Module.End ℂ D :=
  (l.map fun i => (T.field i).scaled f).prod

def SeparatedFields.localWord (f : TimeTest) (l : List ι) : ℝ → Module.End ℂ D :=
  (l.map fun i => (T.field i).localScale b f).prod

def SeparatedFields.sign (i : ι) (l : List ι) : ℂ :=
  (l.map fun j => gradePhase (T.odd i) (T.odd j)).prod

theorem SeparatedFields.word_cons (f : TimeTest) (i : ι) (l : List ι) :
    T.word f (i::l) = (T.field i).scaled f * T.word f l := by
  simp [SeparatedFields.word]

theorem SeparatedFields.word_append (f : TimeTest) (l a : List ι) :
    T.word f (l++a) = T.word f l * T.word f a := by
  simp [SeparatedFields.word]

theorem SeparatedFields.local_cons (f : TimeTest) (i : ι) (l : List ι) :
    T.localWord f (i::l) = (T.field i).localScale b f * T.localWord f l := by
  simp [SeparatedFields.localWord]

theorem SeparatedFields.sign_sq (i : ι) (l : List ι) : T.sign i l * T.sign i l = 1 := by
  induction l with
  | nil => simp [SeparatedFields.sign]
  | cons j l ih =>
    rw [show T.sign i (j::l) = gradePhase (T.odd i) (T.odd j) * T.sign i l by
      simp [SeparatedFields.sign]]
    unfold gradePhase
    split <;> simpa using ih

theorem SeparatedFields.exchange (f g : TimeTest) {i j : ι} (h : i ≠ j) :
    (T.field i).localScale b f * (T.field j).localScale b g =
      gradePhase (T.odd i) (T.odd j) •
        ((T.field j).localScale b g * (T.field i).localScale b f) := by
  funext K
  exact T.commute i j h _ _ (fun _ ht => timeLocal_support b _ ht)
    (fun _ ht => timeLocal_support b _ ht)

theorem SeparatedFields.move_right (f g : TimeTest) (i : ι) (l : List ι) (h : i ∉ l) :
    (T.field i).localScale b f * T.localWord g l = T.sign i l •
      (T.localWord g l * (T.field i).localScale b f) := by
  induction l with
  | nil => simp [SeparatedFields.localWord,SeparatedFields.sign]
  | cons j l ih =>
    have hx := not_or.mp (List.mem_cons.not.mp h)
    rw [T.local_cons,← mul_assoc,T.exchange f g hx.1,smul_mul_assoc,mul_assoc,ih hx.2,
      mul_smul_comm,smul_smul,← mul_assoc]
    simp [SeparatedFields.sign]

theorem SeparatedFields.move_left (f g : TimeTest) (i : ι) (l : List ι) (h : i ∉ l) :
    T.localWord g l * (T.field i).localScale b f = T.sign i l •
      ((T.field i).localScale b f * T.localWord g l) := by
  rw [T.move_right f g i l h,smul_smul,T.sign_sq,one_smul]

theorem SeparatedFields.sign_norm (i : ι) (l : List ι) : ‖T.sign i l‖ = 1 := by
  have h := congrArg norm (T.sign_sq i l)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (T.sign i l)]

theorem SeparatedFields.word_window [CompleteSpace H] {P : Type*} {F : P → EnergyPieces D H}
    (S : ∀ w, SeparatedFields ι (F w) m C b) (hc : 0 ≤ C)
    (f : TimeTest) (l : List ι) :
    WindowCost F (fun w => (S w).word f l) (fun w => (S w).localWord f l) := by
  induction l with
  | nil => exact WindowCost.one F
  | cons i l ih =>
    simp_rw [SeparatedFields.word_cons,SeparatedFields.local_cons]
    exact (TimeField.window (fun w => (S w).field i) hc b f).mul ih

end XuGap
