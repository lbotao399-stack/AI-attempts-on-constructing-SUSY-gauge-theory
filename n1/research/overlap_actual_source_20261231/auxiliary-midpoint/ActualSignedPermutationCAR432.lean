import ActualFullPolynomial432

/-! Exact CAR coordinate change by a real signed permutation. The
actual R=gamma_3 Gamma is such a permutation, so no generic Bogoliubov
or exterior continuity theorem is needed for physical heat packing. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
variable {P Q A : Type} [Fintype P] [Fintype Q]
  [DecidableEq P] [DecidableEq Q] [NormedRing A] [NormedAlgebra ℂ A]

def signedFermions (F : Fermions P A) (e : Q≃P) (s : Q→ℂ) : Fermions Q A where
  creation i := s i • F.creation (e i)
  removal i := s i • F.removal (e i)
  vacuum := F.vacuum

omit [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] in
theorem signed_letter (F : Fermions P A) (e : Q≃P) (s : Q→ℂ) (u : Letter Q) :
    letter (signedFermions F e s) u = s u.2 • letter F (u.1,e u.2) := by
  rcases u with ⟨b,i⟩
  cases b <;> rfl

theorem signed_filled (F : Fermions P A) (occ : P→Bool) (h : Filled F occ)
    (e : Q≃P) (s : Q→ℂ) (hs : ∀ q, s q*s q=1) :
    Filled (signedFermions F e s) (occ∘e) where
  normalized := h.normalized
  car := by
    intro u v
    rw [signed_letter,signed_letter]
    rw [smul_mul_smul_comm,smul_mul_smul_comm,mul_comm (s v.2) (s u.2),
      ← smul_add,h.car]
    by_cases hp : u.2=v.2
    · simp [contraction,hp,hs]
    · simp [contraction,hp,e.injective.ne hp]
  left := by
    intro u hu X
    change F.vacuum (letter (signedFermions F e s) u * X)=0
    rw [signed_letter,smul_mul_assoc,map_smul,h.left _ hu,smul_zero]
  right := by
    intro u hu X
    change F.vacuum (X * letter (signedFermions F e s) u)=0
    rw [signed_letter,mul_smul_comm,map_smul,h.right _ hu,smul_zero]

/-- The old physical matrix in new signed permutation coordinates. -/
def signedMatrix (e : Q≃P) (s : Q→ℂ) (H : Matrix P P ℂ) : Matrix Q Q ℂ :=
  fun i j => s i * H (e i) (e j) * s j

omit [DecidableEq P] [DecidableEq Q] in
theorem signed_quantize (F : Fermions P A) (e : Q≃P) (s : Q→ℂ)
    (hs : ∀ q, s q*s q=1) (H : Matrix P P ℂ) :
    quantize (signedFermions F e s) (signedMatrix e s H) = quantize F H := by
  unfold quantize
  calc
    _ = ∑ i : Q, ∑ j : Q, H (e i) (e j) • (F.creation (e i) * F.removal (e j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [signedFermions,signedMatrix,smul_mul_smul_comm,smul_smul]
      congr 1
      calc
        (s i * H (e i) (e j) * s j) * (s i * s j) =
            H (e i) (e j) * (s i*s i) * (s j*s j) := by ring
        _ = H (e i) (e j) := by rw [hs,hs,mul_one,mul_one]
    _ = _ := by
      apply Fintype.sum_equiv e
      intro i
      apply Fintype.sum_equiv e
      intro j
      rfl

/-- Exact inverse single physical letter, preserving arbitrary words by
multiplicativity. No term dependent ordering signs are invented. -/
theorem signed_old_letter (F : Fermions P A) (e : Q≃P) (s : Q→ℂ)
    (hs : ∀ q, s q*s q=1) (u : Letter P) :
    letter F u = s (e.symm u.2) •
      letter (signedFermions F e s) (u.1,e.symm u.2) := by
  rw [signed_letter,smul_smul,hs,one_smul]
  simp

/-- Exact inverse pullback of each complete ordered monomial. The scalar
sign product is kept with that monomial, including repeated slots. -/
def pullWord (e : Q≃P) (w : List (Letter P)) : List (Letter Q) :=
  w.map fun u => (u.1,e.symm u.2)

def pullSign (e : Q≃P) (s : Q→ℂ) (w : List (Letter P)) : ℂ :=
  (w.map fun u => s (e.symm u.2)).prod

theorem signed_old_word (F : Fermions P A) (e : Q≃P) (s : Q→ℂ)
    (hs : ∀ q, s q*s q=1) (w : List (Letter P)) :
    word F w = pullSign e s w • word (signedFermions F e s) (pullWord e w) := by
  induction w with
  | nil => simp [pullWord,pullSign,word]
  | cons u w ih =>
    simp only [pullWord,pullSign,List.map_cons,List.prod_cons,word_cons]
    rw [signed_old_letter F e s hs u,ih,smul_mul_smul_comm]
    rfl

def pullPolynomial (e : Q≃P) (s : Q→ℂ) (p : OrderedPolynomial P) :
    OrderedPolynomial Q :=
  p.map fun u => (u.1*pullSign e s u.2,pullWord e u.2)

theorem signed_old_polynomial (F : Fermions P A) (e : Q≃P) (s : Q→ℂ)
    (hs : ∀ q, s q*s q=1) (p : OrderedPolynomial P) :
    evaluatePolynomial F p =
      evaluatePolynomial (signedFermions F e s) (pullPolynomial e s p) := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    simp only [evaluatePolynomial,pullPolynomial,List.map_cons,List.sum_cons]
    rw [signed_old_word F e s hs,smul_smul]
    exact congrArg (fun a => (u.1*pullSign e s u.2) •
      word (signedFermions F e s) (pullWord e u.2) + a) ih

end TwistedVacuum
#print axioms TwistedVacuum.signed_filled
#print axioms TwistedVacuum.signed_quantize
#print axioms TwistedVacuum.signed_old_letter

#print axioms TwistedVacuum.signed_old_polynomial
