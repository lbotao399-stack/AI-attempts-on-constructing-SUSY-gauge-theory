import ActualExponent

/-! Consequences of the actual literal nilpotent factorial exponential:
evenness, reflection conjugacy, separated scalar factorization, addition
law, and the finite source identity of Translations (2),(5),(6). All statements
are for ordered positional coefficients; an auxiliary insertion may be an
arbitrary unsymmetrized coefficient family. No logarithm/positivity of it. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Exponent
open Step17Prep.Subset
open scoped BigOperators
variable {L : Type}

/-- Two anchored solutions agree on every positional list, by induction on
its length; no assumed analytic uniqueness or convergence. -/
theorem anchor_unique (grade : L → Bool) (D E F : Coeff L)
    (hE : AnchoredExpLaw grade D E) (hF : AnchoredExpLaw grade D F) : E = F := by
  funext w
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil => rw [hE.1,hF.1]
    | cons a w =>
      rw [hE.2,hF.2]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hlen : p.kept.length < (a::w).length := by
        have hh := (split_sublists grade w p hp).2.length_le
        simp only [List.length_cons]; omega
      rw [ih p.kept hlen]

/-- The anchored law is exactly the head-coefficient equation associated to
the actual signed convolution, with unit initial coefficient. -/
theorem anchor_iff (grade : L → Bool) (D E : Coeff L) :
    AnchoredExpLaw grade D E ↔ E []=1 ∧ ∀ a, head a E = conv grade (head a D) E := by
  constructor
  · intro h
    refine ⟨h.1,fun a => ?_⟩
    funext w
    exact h.2 a w
  · intro h
    exact ⟨h.1,fun a w => congrFun (h.2 a) w⟩

theorem actualExp_even (grade : L → Bool) (D : Coeff L)
    (hzero : D []=0) (heven : EvenCoeff grade D) : EvenCoeff grade (actualExp grade D) :=
  anchored_even grade D _ (actualExp_anchor grade D hzero heven) heven

theorem actualExp_unit (grade : L → Bool) (D : Coeff L) : actualExp grade D []=1 := by
  simp [actualExp,truncExp_apply,oneCoeff]

/-- No coefficient joins separated blocks in D, so the actual exponential
factorizes on the same ordered subword family. -/
theorem actualExp_factor (grade : L → Bool) (D : Coeff L)
    (hzero : D []=0) (heven : EvenCoeff grade D) (u v : List L)
    (hD : ∀ p q : List L, p.Sublist u → q.Sublist v → p ≠ [] → q ≠ [] → D (p++q)=0) :
    actualExp grade D (u++v) = actualExp grade D u * actualExp grade D v :=
  anchored_factor grade D _ (actualExp_anchor grade D hzero heven) u v hD

/-- Even coefficients remain even under sum and opposite sign. -/
theorem even_add (grade : L → Bool) (F G : Coeff L)
    (hF : EvenCoeff grade F) (hG : EvenCoeff grade G) : EvenCoeff grade (F+G) := by
  intro w hw
  by_cases hf : F w=0
  · apply hG
    simpa [hf] using hw
  · exact hF _ hf
theorem even_neg (grade : L → Bool) (F : Coeff L) (hF : EvenCoeff grade F) : EvenCoeff grade (-F) := by
  intro w hw
  apply hF
  simpa only [Pi.neg_apply,neg_ne_zero] using hw

theorem even_sub (grade : L → Bool) (F G : Coeff L)
    (hF : EvenCoeff grade F) (hG : EvenCoeff grade G) : EvenCoeff grade (F-G) := by
  rw [sub_eq_add_neg]
  exact even_add grade F (-G) hF (even_neg grade G hG)

/-- Evenness is preserved by the exact positional convolution. -/
theorem conv_even (grade : L → Bool) (F G : Coeff L)
    (hF : EvenCoeff grade F) (hG : EvenCoeff grade G) : EvenCoeff grade (conv grade F G) := by
  intro w hw
  by_contra hodd
  apply hw
  unfold conv correctedValue
  have hz : (splits grade w).map (fun p => p.sign*F p.removed*G p.kept) =
      (splits grade w).map (fun _ => (0:ℂ)) := by
    apply List.map_congr_left
    intro p hp
    by_cases hf : F p.removed=0
    · simp [hf]
    by_cases hg : G p.kept=0
    · simp [hg]
    exact (hodd (split_grade grade w p hp ▸ (hF _ hf).add (hG _ hg))).elim
  rw [hz]
  simp

/-- Reversing every actual label/profile on a list acts on coefficients
anti-linearly. The old parity-preserving reflection permutation is used. -/
def Reflects (r : L → L) (F : Coeff L) : Prop := ∀ w, F (reflectList r w) = star (F w)

theorem conv_reflects (grade : L → Bool) (r : L → L) (hr : ∀ a, grade (r a)=grade a)
    (F G : Coeff L) (hF : EvenCoeff grade F) (rF : Reflects r F) (rG : Reflects r G) :
    Reflects r (conv grade F G) := by
  intro w
  unfold conv correctedValue
  rw [((splits_reflect grade r hr w).map (fun p => p.sign*F p.removed*G p.kept)).sum_eq,
    List.map_map]
  change _ = (starAddEquiv : ℂ ≃+ ℂ) _
  rw [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def]
  rw [reflected_split_coefficient grade r F w p hp hF rF]
  rw [show G (reflectSplit grade r p).kept = star (G p.kept) from rG p.kept]
  simp [star_mul,mul_comm]

theorem one_reflects (r : L → L) : Reflects r (oneCoeff : Coeff L) := by
  intro w
  cases w <;> simp [reflectList,oneCoeff]

theorem power_reflects (grade : L → Bool) (r : L → L) (hr : ∀ a, grade (r a)=grade a)
    (D : Coeff L) (hD : EvenCoeff grade D) (rD : Reflects r D) (n : ℕ) : Reflects r (power grade D n) := by
  induction n with
  | zero => exact one_reflects r
  | succ n ih => exact conv_reflects grade r hr D _ hD rD ih

/-- Reflection conjugacy of the actual finite exp(D), not a hypothesized E
identity. Complex coefficients are conjugated; factorials are real. -/
theorem actualExp_reflects (grade : L → Bool) (r : L → L) (hr : ∀ a, grade (r a)=grade a)
    (D : Coeff L) (hD : EvenCoeff grade D) (rD : Reflects r D) : Reflects r (actualExp grade D) := by
  intro w
  unfold actualExp
  rw [truncExp_apply,truncExp_apply]
  have hl : (reflectList r w).length=w.length := by simp [reflectList]
  rw [hl]
  simp only [star_sum,star_mul,star_inv₀,star_natCast]
  apply Finset.sum_congr rfl
  intro n hn
  rw [power_reflects grade r hr D hD rD n w,mul_comm]

/-- For commuting even scalar exponents, the literal exponential of a sum
is the actual positional product of the two factorial exponentials. We use
the proved anchored recurrence and its proved uniqueness, not a presumed
formal commutative algebra. -/
theorem actualExp_add (grade : L → Bool) (D C : Coeff L)
    (d0 : D []=0) (c0 : C []=0) (dEven : EvenCoeff grade D) (cEven : EvenCoeff grade C) :
    actualExp grade (D+C) = conv grade (actualExp grade D) (actualExp grade C) := by
  let E := actualExp grade D
  let F := actualExp grade C
  have hD := (anchor_iff grade D E).mp (actualExp_anchor grade D d0 dEven)
  have hC := (anchor_iff grade C F).mp (actualExp_anchor grade C c0 cEven)
  apply anchor_unique grade (D+C)
  · exact actualExp_anchor grade (D+C) (by simp [d0,c0]) (even_add grade D C dEven cEven)
  · apply (anchor_iff grade (D+C) (conv grade E F)).mpr
    refine ⟨?_,fun a => ?_⟩
    · simp [conv,correctedValue,splits,hD.1,hC.1]
    · have hEven := actualExp_even grade D d0 dEven
      rw [head_conv_even grade a E F hEven,hD.2 a,hC.2 a,conv_assoc,
        ← conv_assoc grade E (head a C) F,conv_comm_even grade E (head a C) hEven,conv_assoc]
      rw [← conv_add_left]
      rfl

/-- Exact finite physical scalar change (2),(5): if C is the old subtracted
scalar coefficient and P_C the averaged one, then replacing C in the starting
exponent gives corrected Z = exp(C-P_C) Z. Every coefficient uses the same
original Z; Zns may include an auxiliary observation with arbitrary constant
coefficient. Neither logarithms nor individual coefficient division appear. -/
theorem finite_source_correction (grade : L → Bool) (C PC Zns : Coeff L)
    (c0 : C []=0) (pc0 : PC []=0) (cEven : EvenCoeff grade C) (pcEven : EvenCoeff grade PC) :
    conv grade (actualExp grade (-PC)) Zns =
      conv grade (actualExp grade (C-PC)) (conv grade (actualExp grade (-C)) Zns) := by
  rw [← conv_assoc,← actualExp_add grade (C-PC) (-C)
    (by simp [c0,pc0]) (by simp [c0]) (even_sub grade C PC cEven pcEven) (even_neg grade C cEven)]
  congr 1
  congr 1
  abel

#print axioms anchor_unique
#print axioms actualExp_even
#print axioms actualExp_factor
#print axioms conv_even
#print axioms conv_reflects
#print axioms power_reflects
#print axioms actualExp_reflects
#print axioms actualExp_add
#print axioms finite_source_correction
end Step17Prep.Exponent
