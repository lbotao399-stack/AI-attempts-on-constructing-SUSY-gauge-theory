import ChargeLimit.LocalForm
import ChargeLimit.FieldDrift
import ChargeLimit.Residual

/-! The local Ward residuals as homogeneous polynomials of degree
at most three. The coefficients, tests and all finite cutoffs are
independent of the Hilbert realization. -/
noncomputable section
open Paper Complex
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Moment

variable {f : Test}

lemma current (z y : ℂ) (μ α : Fin 4) (hf : HasCompactSupport (⇑f)) :
    Form 1 true (fun T => T.supercurrent z y μ α f) := by
  unfold QuantumTheory.supercurrent
  iterate 3
    apply Form.sum
    intro _ _
  exact (Form.field (.strength _ _ _) hf).smul _

lemma current_star (z y : ℂ) (μ α : Fin 4) (hf : HasCompactSupport (⇑f)) :
    Form 1 true (fun T => currentStar T z y μ α f) := by
  unfold currentStar
  iterate 3
    apply Form.sum
    intro _ _
  exact (Form.dagger (.strength _ _ _) hf).smul _

lemma left (z y : ℂ) (α : Fin 2) (i : ℕ) :
    Form 1 true (fun T => leftTest T z y α i) :=
  current z y 3 (Fin.castAdd 2 α) (supported.compact (standard_covered i))

lemma right (z y : ℂ) (α : Fin 2) (i : ℕ) :
    Form 1 true (fun T => rightTest T z y α i) :=
  current_star z y 3 (Fin.castAdd 2 α) (supported.compact (standard_covered i))

lemma div (z y : ℂ) (α : Fin 4) (hf : HasCompactSupport (⇑f)) :
    Form 1 true (fun T => divCurrent T z y α f) := by
  unfold divCurrent
  apply Form.sum
  exact fun μ _ => current z y μ α (partial_compact hf μ)

lemma drift (k : Fin 4 → ℂ) (l : Paper.Field) (hf : HasCompactSupport (⇑f)) :
    Form 1 (parity l) (fun T => driftField T k l f) := by
  unfold driftField
  apply Form.sum
  exact fun μ _ => (Form.field l (partial_compact hf μ)).smul _

def rhs (w : ℂ) (α : Fin 2) (b : Bool) (f : Test) : Family := fun T =>
  varied T w α b f

lemma rhs_value {T : QuantumTheory} (u v : T.domain) (w : ℂ) (α : Fin 2) (b : Bool) (f : Test) :
    element (rhs w α b f T) u v = variation T w α b f u v :=
  varied_inner T w α b f u v

lemma rhs_form (w : ℂ) (α : Fin 2) (b : Bool) (hf : HasCompactSupport (⇑f)) :
    Form 1 true (rhs w α b f) := by
  cases b
  · exact Form.zero _ _
  refine Form.smul (A:=fun T => ∑ ρ, ∑ σ, ∑ β,
    (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β •
      T.field (.strength ρ σ β) f) ?_ w
  iterate 3
    apply Form.sum
    intro _ _
  exact (Form.field (.strength _ _ _) hf).smul _

lemma single (z y : ℂ) (α : Fin 2) (n : ℕ) (b : Bool) (hf : HasCompactSupport (⇑f)) :
    Form 2 true (fun T => singleAt T z y α n b f) :=
  (left z y α (innerIndex n)).action (Form.field (.bilinear b) hf) 1

lemma double {J K : ∀ T : QuantumTheory, ℕ → Op T} (h : ∀ i, Form 1 true (fun T => J T i))
    (k : ∀ i, Form 1 true (fun T => K T i)) (n : ℕ) (l : Paper.Field)
    (hf : HasCompactSupport (⇑f)) :
    Form 3 (parity l) (fun T => doubleAt (J T) (K T) n l f) := by
  let s := sign (parity l)
  have hA := Form.field l hf
  have he := ((h (outerIndex n)).action ((k (innerIndex n)).action hA s) (-s)).add
    ((k (outerIndex n)).action ((h (innerIndex n)).action hA s) (-s))
  rw [show xor true (xor true (parity l)) = parity l by cases parity l <;> rfl] at he
  exact he

def operator (n : ℕ) (f : Test) (z y w t : ℂ) : Slot → Family
  | .div α => fun T => divCurrent T z y α f
  | .single α b => (fun T => singleAt T z y α n b f) - rhs w α b f
  | .mixed α β l => (fun T => doubleAt (leftTest T z y α) (rightTest T z y β) n l f) -
      t • (fun T => driftField T (mixedWeight α β) l f)
  | .pure α β l => fun T => doubleAt (leftTest T z y α) (leftTest T z y β) n l f

def degree : Slot → ℕ
  | .div _ => 1
  | .single _ _ => 2
  | _ => 3

def odd : Slot → Bool
  | .div _ | .single _ _ => true
  | .mixed _ _ l | .pure _ _ l => parity l

theorem degree_le (s : Slot) : degree s ≤ 3 := by cases s <;> simp [degree]

theorem operator_form (n : ℕ) (hf : HasCompactSupport (⇑f)) (z y w t : ℂ) (s : Slot) :
    Form (degree s) (odd s) (operator n f z y w t s) := by
  cases s with
  | div α => exact div z y α hf
  | single α b => exact (single z y α n b hf).sub ((rhs_form w α b hf).mono (by decide))
  | mixed α β l =>
    exact (double (left z y α) (right z y β) n l hf).sub
      (((drift (mixedWeight α β) l hf).smul t).mono (by decide))
  | pure α β l => exact double (left z y α) (left z y β) n l hf

theorem operator_value {T : QuantumTheory} (W : SectorBase T) (u v : T.domain)
    (n : ℕ) (hf : HasCompactSupport (⇑f)) (z y w t : ℂ) (s : Slot) :
    residual u v n f z y w t s = element (operator n f z y w t s T) u v := by
  cases s with
  | div => rfl
  | pure => rfl
  | single α b =>
    rw [residual,← rhs_value]
    simp only [operator,Pi.sub_apply,element_eq,map_sub]
  | mixed α β l =>
    rw [residual,field_drift W _ _ hf]
    simp only [operator,Pi.sub_apply,Pi.smul_apply,element_eq,map_sub,map_smul,smul_eq_mul]
    rfl

end ChargeLimit.Physical.Moment
