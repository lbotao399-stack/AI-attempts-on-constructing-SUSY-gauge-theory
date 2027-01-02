import ProtectedIntegral.Displacement

/-! Every occurrence records its own permitted group and noise reads. Repetitions across occurrences are retained. Their group inputs have union exactly the held set. -/
namespace XuGap.ProtectedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open MovingIntegral (Input)
open Filter Topology

structure Plan {J : Type} (s : Finset J) (Λ : Type) where
  kind : Λ → Form
  width : Λ → ℝ
  positive : ∀ i, 0 < width i
  uses : Λ → Finset J
  free : Λ → Finset {j // j ∉ s}
  sub : ∀ i, uses i ⊆ s
  cover : ∀ j ∈ s, ∃ i, j ∈ uses i

variable {J Λ : Type} {s : Finset J} (p : Plan s Λ)

abbrev Coefficient := ∀ i, (p.uses i → SU2) → (p.free i → Fin 3 → ℝ) → ℂ

def sample (b : Coefficient p) (i : Λ) (U : Input s) :=
  b i (fun j => U.1 ⟨j.val,p.sub i j.property⟩) (fun j => U.2 j.val)

def shield (t : ℝ) (i : Λ) (v : J → Fin 3 → ℝ) :=
  ∏ j ∈ p.uses i, cutoff (p.width i) t (v j)

variable [Fintype Λ]

def assemble (t : ℝ) (b : Coefficient p) (U : Input s) (v : J → Fin 3 → ℝ) :=
  ∏ i, apply (p.kind i) (sample p b i U) (shield p t i v)

def bill (b : Coefficient p) (U : Input s) :=
  ∏ i, amplitude (p.kind i) (sample p b i U)

def rate (N : ℕ) (D : ℝ) (C B : Λ → ℝ) :=
  ∑ i, speed (p.kind i) N ((p.uses i).card * charge N D (C i)) (B i)

variable {t : ℝ} {N : ℕ} {D : ℝ} {C B : Λ → ℝ} {b : Coefficient p} {U : Input s}
    {v : J → Fin 3 → ℝ}

theorem rate_nn (hd : 0 ≤ D) (hC : ∀ i, Uniform N (p.width i) (C i))
    (hB : ∀ i, 0 ≤ B i) : 0 ≤ rate p N D C B :=
  Finset.sum_nonneg fun i _ => speed_nn _ _
    (mul_nonneg (Nat.cast_nonneg _) (charge_nn _ hd (hC i).1)) (hB i)

theorem supported (ht : 0 < t) (ne : assemble p t b U v ≠ 0) (j : J) (hj : j ∈ s) :
    ∃ i, j ∈ p.uses i ∧ ‖v j‖ ≤ 2*p.width i*t := by
  obtain ⟨i,hi⟩ := p.cover j hj
  refine ⟨i,hi,inside (p.positive i) ht ?_⟩
  intro z
  apply ne
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [show shield p t i v = 0 from Finset.prod_eq_zero hi z]
  exact (apply_zero _ _).1

theorem detected (ne : assemble p t b U v ≠ 0) (i : Λ) : sample p b i U ≠ 0 := by
  intro z
  apply ne
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [z]
  exact (apply_zero _ _).2

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.Plan
#print axioms XuGap.ProtectedIntegral.Coefficient
#print axioms XuGap.ProtectedIntegral.sample
#print axioms XuGap.ProtectedIntegral.shield
#print axioms XuGap.ProtectedIntegral.assemble
#print axioms XuGap.ProtectedIntegral.bill
#print axioms XuGap.ProtectedIntegral.rate
#print axioms XuGap.ProtectedIntegral.rate_nn
#print axioms XuGap.ProtectedIntegral.supported
#print axioms XuGap.ProtectedIntegral.detected
