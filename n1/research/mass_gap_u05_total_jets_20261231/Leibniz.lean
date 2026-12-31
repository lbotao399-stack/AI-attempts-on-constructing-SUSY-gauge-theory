import LatticeDag.Symmetry
import LatticeGap.Checks.Dim

/-! # Leibniz rule on covariant words -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}

section
variable {g : Factor → Raw}

/-! The Leibniz extension on the original noncommutative algebra. -/

def doubled (g : Factor → Raw) : Raw →ₐ[ℂ] TrivSqZeroExt Raw Raw :=
  FreeAlgebra.lift ℂ fun p => TrivSqZeroExt.inl (FreeAlgebra.ι ℂ p) + TrivSqZeroExt.inr (g p)

theorem shadow (g : Factor → Raw) (P : Raw) : (doubled g P).fst = P := by
  have e : (TrivSqZeroExt.fstHom ℂ Raw Raw).comp (doubled g) = AlgHom.id ℂ Raw := by
    apply FreeAlgebra.hom_ext
    funext p
    simp [doubled]
  exact DFunLike.congr_fun e P

def extend (g : Factor → Raw) : Module.End ℂ Raw where
  toFun P := (doubled g P).snd
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem extend_generator (g : Factor → Raw) (p : Factor) :
    extend g (FreeAlgebra.ι ℂ p) = g p := by
  change (doubled g _).snd = _
  simp [doubled]

theorem extend_mul (g : Factor → Raw) (P Q : Raw) :
    extend g (P * Q) = extend g P * Q + P * extend g Q := by
  change (doubled g _).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, shadow, shadow, add_comm]
  rfl

theorem extend_one (g : Factor → Raw) : extend g 1 = 0 := by
  change (doubled g 1).snd = _
  rw [map_one]
  rfl

theorem extend_scalar (g : Factor → Raw) (c : ℂ) : extend g (algebraMap ℂ Raw c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, extend_one, smul_zero]

end

/-! One covariant derivative per factor, preserving the half-weight filtration. -/

def prolong (μ : Fin 4) (p : Factor) : Factor := (p.1.der μ, p.2)

def total (μ : Fin 4) : Module.End ℂ Raw :=
  extend (FreeAlgebra.ι ℂ ∘ prolong μ)

theorem total_generator (μ : Fin 4) (p : Factor) :
    total μ (FreeAlgebra.ι ℂ p) = FreeAlgebra.ι ℂ (prolong μ p) :=
  extend_generator _ _

theorem total_mul (μ : Fin 4) (P Q : Raw) :
    total μ (P * Q) = total μ P * Q + P * total μ Q := extend_mul _ _ _

theorem prolong_weight (μ : Fin 4) (p : Factor) :
    (prolong μ p).1.weight = p.1.weight + 2 := by
  obtain ⟨_ | _, a⟩ := p <;> simp [prolong, Letter.der, Letter.weight] <;> omega

theorem prepend_raw (p : Factor) (h : P ∈ rawDim n) :
    FreeAlgebra.ι ℂ p * P ∈ rawDim (p.1.weight + n) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, -, hw, rfl⟩ := h
    rw [← word_cons]
    exact Submodule.subset_span ⟨p :: l, List.cons_ne_nil _ _, by simp [wordWeight] at *; omega, rfl⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | smul c _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a

theorem total_word (μ : Fin 4) (l : List Factor) :
    total μ (word l) ∈ rawDim (wordWeight l + 2) := by
  induction l with
  | nil => rw [word_nil, total, extend_one]; exact zero_mem _
  | cons p l ih =>
    have hw : wordWeight (p :: l) = p.1.weight + wordWeight l := by simp [wordWeight]
    rw [word_cons, total_mul, total_generator, ← word_cons, hw]
    refine add_mem (Submodule.subset_span ⟨_, List.cons_ne_nil _ _, ?_, rfl⟩) ?_
    · change (prolong μ p).1.weight + wordWeight l ≤ _
      rw [prolong_weight]; omega
    rw [Nat.add_assoc]
    exact prepend_raw p ih

theorem total_raw (μ : Fin 4) (h : P ∈ rawDim n) :
    total μ P ∈ rawDim (n+2) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, -, hw, rfl⟩ := h
    exact rawDim_mono (Nat.add_le_add_right hw 2) (total_word μ l)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

/-! Color rotations, parity and antilinear order reversal. -/

theorem total_turn (μ : Fin 4) (u : SU2) (P : Raw) :
    total μ (turn u P) = turn u (total μ P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, total, extend_scalar, map_zero]
  | grade1 p =>
    simp only [turn_ι, total_generator, map_sum, map_smul]
    rfl
  | mul P Q h h' => simp only [map_mul, total_mul, h, h', map_add]
  | add P Q h h' => simp only [map_add, h, h']

theorem total_poly (μ : Fin 4) (h : P ∈ polyDim n) :
    total μ P ∈ polyDim (n+2) :=
  ⟨total_raw μ h.1, fun u => by rw [← total_turn, h.2]⟩

theorem total_par (μ : Fin 4) (P : Raw) :
    total μ (par P) = par (total μ P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, total, extend_scalar, map_zero]
  | grade1 p =>
    simp only [par_ι, total_generator, map_smul]
    obtain ⟨_ | _, a⟩ := p <;> rfl
  | mul P Q h h' => simp only [map_mul, total_mul, h, h', map_add]
  | add P Q h h' => simp only [map_add, h, h']

theorem total_refl_factor (μ ν : Fin 4) (p : Factor) :
    total μ (reflFactor ν p) = (dirSign ν μ : ℂ) • reflFactor ν (prolong μ p) := by
  have sq : (dirSign ν μ : ℂ) * ↑(dirSign ν μ) = 1 := by
    rw [← Complex.ofReal_mul, dirSign_sq, Complex.ofReal_one]
  obtain ⟨_ | _, a⟩ := p
  · rename_i ds ρ σ
    simp only [prolong, Letter.der, reflFactor_curv, sign_cons, map_smul, total_generator, smul_smul]
    congr 1
    linear_combination - ↑(dirSign ν ρ) * ↑(dirSign ν σ) * sign ν ds * sq
  simp only [prolong, Letter.der, reflFactor_gluino, sign_cons, map_smul, total_generator, map_sum, smul_smul]
  congr 1
  linear_combination - phase * sign ν _ * sq

theorem total_refl (μ ν : Fin 4) (P : Raw) :
    total μ (refl ν P) = (dirSign ν μ : ℂ) • refl ν (total μ P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp [refl_scalar, total, extend_scalar]
  | grade1 p => rw [refl_ι, total_generator, refl_ι, total_refl_factor]
  | mul P Q h h' =>
    rw [refl_mul, total_mul, h, h', total_mul, map_add, smul_add, refl_mul, refl_mul,
      smul_mul_assoc, mul_smul_comm, add_comm]
  | add P Q h h' => simp only [map_add, h, h', smul_add]

#print axioms TotalJets.doubled
#print axioms TotalJets.shadow
#print axioms TotalJets.extend
#print axioms TotalJets.extend_generator
#print axioms TotalJets.extend_mul
#print axioms TotalJets.extend_one
#print axioms TotalJets.extend_scalar
#print axioms TotalJets.prolong
#print axioms TotalJets.total
#print axioms TotalJets.total_generator
#print axioms TotalJets.total_mul
#print axioms TotalJets.prolong_weight
#print axioms TotalJets.prepend_raw
#print axioms TotalJets.total_word
#print axioms TotalJets.total_raw
#print axioms TotalJets.total_turn
#print axioms TotalJets.total_poly
#print axioms TotalJets.total_par
#print axioms TotalJets.total_refl_factor
#print axioms TotalJets.total_refl

end TotalJets
end
