import TensorJets.Expressions

/-! # Brackets on noncommutative covariant jets -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag TotalJets
variable {i j k l r a b : Fin 4} {ds : List (Fin 4)} {m t : ℕ}
variable {V W : Label}
open LatticeGap.Smooth
variable {Φ : Smooth} {x y : R4} {c : Fin 3}
variable {w v : R4 → Fin 3 → ℂ}
open JetExpr
variable {e : JetExpr} {s u : ℝ}

/-! Linear and quadratic coordinate changes on the raw algebra. -/

def slide (i j : Fin 4) : Module.End ℂ Raw :=
  TotalJets.extend (fun p => linearTerm p.2 (drag i j p.1))

def bend (i : Fin 4) : Module.End ℂ Raw :=
  TotalJets.extend (fun p => quadraticTerm p.2 (drag i i p.1))

theorem slide_letter (i j : Fin 4) (p : Factor) :
    slide i j (FreeAlgebra.ι ℂ p) = linearTerm p.2 (drag i j p.1) :=
  extend_generator _ _

theorem bend_letter (i : Fin 4) (p : Factor) :
    bend i (FreeAlgebra.ι ℂ p) = quadraticTerm p.2 (drag i i p.1) :=
  extend_generator _ _

theorem slide_mul (i j : Fin 4) (P Q : Raw) :
    slide i j (P * Q) = slide i j P * Q + P * slide i j Q := extend_mul _ _ _

theorem bend_mul (i : Fin 4) (P Q : Raw) :
    bend i (P * Q) = bend i P * Q + P * bend i Q := extend_mul _ _ _

theorem slide_curv (i j ρ σ : Fin 4) (c : Fin 3) :
    slide i j (FreeAlgebra.ι ℂ (.curv [] ρ σ,c)) =
      (if ρ = i then FreeAlgebra.ι ℂ (.curv [] j σ,c) else 0) +
      (if σ = i then FreeAlgebra.ι ℂ (.curv [] ρ j,c) else 0) := by
  rw [slide_letter]
  simp [drag,tensor,linearTerm,linear_tick,emit]

theorem bend_curv (i ρ σ : Fin 4) (c : Fin 3) :
    bend i (FreeAlgebra.ι ℂ (.curv [] ρ σ,c)) = 0 := by
  rw [bend_letter]
  simp [drag,tensor,quadraticTerm,quadratic_tick]

theorem slide_spin (i j α : Fin 4) (c : Fin 3) :
    slide i j (FreeAlgebra.ι ℂ (.gluino [] α,c)) = 0 := by rw [slide_letter]; rfl

theorem bend_spin (i α : Fin 4) (c : Fin 3) :
    bend i (FreeAlgebra.ι ℂ (.gluino [] α,c)) = 0 := by rw [bend_letter]; rfl

theorem slide_total (i j k : Fin 4) (P : Raw) :
    slide i j (total k P) =
      total k (slide i j P) + if k = i then total j P else 0 := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp [total,slide,extend_scalar]
  | grade1 p =>
    rw [total_generator,slide_letter,slide_letter,total_generator]
    exact linear_der i j k p.2 p.1
  | mul P Q d d' =>
    simp only [total_mul,slide_mul,map_add,d,d']
    split <;> simp only [add_mul,mul_add,zero_mul,mul_zero] <;> abel
  | add P Q d d' =>
    simp only [map_add,d,d']
    split <;> abel

theorem bend_total (i k : Fin 4) (P : Raw) :
    bend i (total k P) =
      total k (bend i P) + if k = i then slide i i P else 0 := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp [total,bend,slide,extend_scalar]
  | grade1 p =>
    rw [total_generator,bend_letter,bend_letter,slide_letter]
    exact quadratic_der i i k p.2 p.1
  | mul P Q d d' =>
    simp only [total_mul,bend_mul,slide_mul,map_add,d,d']
    split <;> simp only [add_mul,mul_add,zero_mul,mul_zero] <;> abel
  | add P Q d d' =>
    simp only [map_add,d,d']
    split <;> abel

theorem jet_induction {f : Raw → Prop}
    (F : ∀ ρ σ c, f (FreeAlgebra.ι ℂ (.curv [] ρ σ,c)))
    (G : ∀ α c, f (FreeAlgebra.ι ℂ (.gluino [] α,c)))
    (D : ∀ μ P, f P → f (total μ P))
    (C : ∀ c : ℂ, f (algebraMap ℂ Raw c))
    (A : ∀ P Q, f P → f Q → f (P+Q))
    (M : ∀ P Q, f P → f Q → f (P*Q))
    (P : Raw) : f P := by
  induction P using FreeAlgebra.induction with
  | grade0 c => exact C c
  | grade1 p =>
    obtain ⟨_ | _, c⟩ := p
    · rename_i ds ρ σ
      induction ds with
      | nil => exact F _ _ _
      | cons μ ds ih => have h := D μ _ ih; rw [total_generator] at h; exact h
    rename_i ds α
    induction ds with
    | nil => exact G _ _
    | cons μ ds ih => have h := D μ _ ih; rw [total_generator] at h; exact h
  | mul P Q h g => exact M P Q h g
  | add P Q h g => exact A P Q h g

/-! Lie brackets and counts on all raw words. -/

def delta (i k : Fin 4) : ℂ := if k = i then 1 else 0

theorem delta_if (i k : Fin 4) (P : Raw) :
    delta i k • P = if k = i then P else 0 := by
  unfold delta
  split <;> simp

theorem slot_rule (i j ρ σ : Fin 4) (c : Fin 3) :
    slide i j (FreeAlgebra.ι ℂ (.curv [] ρ σ,c)) =
      delta i ρ • FreeAlgebra.ι ℂ (.curv [] j σ,c) +
      delta i σ • FreeAlgebra.ι ℂ (.curv [] ρ j,c) := by
  rw [slide_curv,delta_if,delta_if]

theorem shift_rule (i j k : Fin 4) (P : Raw) :
    slide i j (total k P) =
      total k (slide i j P) + delta i k • total j P := by
  rw [slide_total,delta_if]

theorem bend_slide (i : Fin 4) (P : Raw) :
    bend i (slide i i P) = slide i i (bend i P) + bend i P := by
  induction P using jet_induction with
  | F ρ σ c => simp only [slot_rule,map_add,map_smul,bend_curv,map_zero,smul_zero,add_zero]
  | G α c => simp only [slide_spin,bend_spin,map_zero,add_zero]
  | D k P h =>
    simp only [slide_total,bend_total,map_add,h]
    split <;> simp only [map_zero,bend_total] <;> abel
  | C c => simp [slide,bend,extend_scalar]
  | A P Q d e => simp only [map_add,d,e]; abel
  | M P Q d e => simp only [bend_mul,slide_mul,map_add,d,e,add_mul,mul_add]; abel

theorem slide_slide (i j k l : Fin 4) (P : Raw) :
    slide i j (slide k l P) = slide k l (slide i j P) +
      delta i l • slide k j P - delta k j • slide i l P := by
  induction P using jet_induction with
  | F ρ σ c =>
    simp only [slot_rule,map_add,map_smul]
    module
  | G α c => simp [slide_spin]
  | D μ P d =>
    simp only [shift_rule,map_add,map_smul,d,map_sub]
    module
  | C c => simp [slide,extend_scalar]
  | A P Q d e => simp only [map_add,d,e,smul_add]; abel
  | M P Q d e =>
    simp only [slide_mul,map_add,d,e,add_mul,mul_add,sub_mul,mul_sub,
      smul_add,smul_mul_assoc,mul_smul_comm]
    abel

#print axioms TensorJets.slide
#print axioms TensorJets.bend
#print axioms TensorJets.slide_letter
#print axioms TensorJets.bend_letter
#print axioms TensorJets.slide_mul
#print axioms TensorJets.bend_mul
#print axioms TensorJets.slide_curv
#print axioms TensorJets.bend_curv
#print axioms TensorJets.slide_spin
#print axioms TensorJets.bend_spin
#print axioms TensorJets.slide_total
#print axioms TensorJets.bend_total
#print axioms TensorJets.jet_induction
#print axioms TensorJets.delta
#print axioms TensorJets.delta_if
#print axioms TensorJets.slot_rule
#print axioms TensorJets.shift_rule
#print axioms TensorJets.bend_slide
#print axioms TensorJets.slide_slide

end TensorJets
end
