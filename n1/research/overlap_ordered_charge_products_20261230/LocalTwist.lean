import LocalWords

/-!
# Moving the largest difference past a local polynomial

Only the twisted relation on generators is assumed. Mixed parity is
allowed. The binary products below never exchange their factors.
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

variable {f : Filter I} {L : Set (Family I E)} {X : Family I E}

/-- The difference X between the localized and global charge passes A. -/
def Slides (f : Filter I) (L : Set (Family I E)) (X A : Family I E) : Prop :=
  ∃ B, Poly L B ∧ ∀ᶠ i in f, X i * A i = B i * X i

theorem slides_poly (base : ∀ A ∈ L, Slides f L X A) {A} (h : Poly L A) :
    Slides f L X A := by
  induction h with
  | gen ha => exact base _ ha
  | unit => exact ⟨1, .unit, Eventually.of_forall fun _ => by simp⟩
  | plus ha hb ia ib =>
    obtain ⟨B, hb', eb⟩ := ia
    obtain ⟨C, hc, ec⟩ := ib
    refine ⟨B+C, .plus hb' hc, ?_⟩
    filter_upwards [eb, ec] with i hi hj
    rw [Pi.add_apply, Pi.add_apply, mul_add, hi, hj, add_mul]
  | mul ha hb ia ib =>
    obtain ⟨B, hb', eb⟩ := ia
    obtain ⟨C, hc, ec⟩ := ib
    refine ⟨B*C, .mul hb' hc, ?_⟩
    filter_upwards [eb, ec] with i hi hj
    rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, hi, mul_assoc, hj, mul_assoc]
  | scalar c ha ia =>
    obtain ⟨B, hb, eb⟩ := ia
    refine ⟨c • B, .scalar c hb, ?_⟩
    filter_upwards [eb] with i hi
    rw [Pi.smul_apply, Pi.smul_apply, mul_smul_comm, hi, smul_mul_assoc]

/-- A letter is local or is a vacuum-annihilating global operator with
a local Leibniz rule. -/
def Allowed (L : Set (Family I E)) (Ω : E) (A : Family I E) : Prop :=
  Poly L A ∨ ((∀ i, A i Ω = 0) ∧ ∀ B ∈ L, Push L A B)

theorem normal_order (Ω : E) (w : List (Family I E)) (hw : ∀ A ∈ w, Allowed L Ω A) :
    ∃ D, Poly L D ∧ ∀ i, w.prod i Ω = D i Ω := by
  induction w with
  | nil => exact ⟨1, .unit, fun _ => rfl⟩
  | cons A w ih =>
    obtain ⟨D, hd, eq⟩ := ih (fun a h => hw _ (List.mem_cons_of_mem _ h))
    rcases hw A List.mem_cons_self with ha | ⟨zero, ha⟩
    · exact ⟨A*D, .mul ha hd, fun i => by
        simp only [List.prod_cons, Pi.mul_apply, Module.End.mul_apply, eq]⟩
    obtain ⟨F, B, hf, _, e⟩ := push_poly ha hd
    refine ⟨F, hf, fun i => ?_⟩
    have step := congrArg (fun R : Family I E => R i Ω) e
    simpa only [List.prod_cons, Pi.mul_apply, Pi.add_apply, Module.End.mul_apply,
      zero, map_zero, LinearMap.add_apply, add_zero, eq] using step

#print axioms LocalCharge.Slides
#print axioms LocalCharge.slides_poly
#print axioms LocalCharge.Allowed
#print axioms LocalCharge.normal_order
end LocalCharge
