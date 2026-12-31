import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Riesz vectors on successive spans of powers

All constructions take place in the initial inner product space. It need
not be complete. Each Krylov subspace used below is finite dimensional.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Finset
namespace SectorGap.Defect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (D : Module.End ℂ E) (x : E) (f : E →L[ℂ] ℂ)

def space : ℕ → Submodule ℂ E
  | 0 => ⊥
  | n+1 => space n ⊔ Submodule.span ℂ {(D ^ n) x}

theorem finite (n : ℕ) : FiniteDimensional ℂ (space D x n) := by
  induction n with
  | zero => rw [space]; infer_instance
  | succ n ih =>
    rw [space]
    letI := ih
    infer_instance

theorem next (n : ℕ) : space D x n ≤ space D x (n+1) := by
  rw [space]
  exact le_sup_left

theorem increasing : Monotone (space D x) :=
  monotone_nat_of_le_succ (next D x)

theorem top_mem (n : ℕ) : (D^n) x ∈ space D x (n+1) := by
  rw [space]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem first_mem (n : ℕ) : x ∈ space D x (n+1) :=
  increasing D x (Nat.succ_le_succ (Nat.zero_le n)) (by simpa using top_mem D x 0)

theorem separate {n : ℕ} {w : E} (h : w ∈ space D x (n+1)) :
    ∃ y ∈ space D x n, ∃ t : ℂ, y + t • (D^n) x = w := by
  rw [space] at h
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨y,hy,t,rfl⟩

theorem shift {n : ℕ} {w : E} (h : w ∈ space D x n) :
    D w ∈ space D x (n+1) := by
  induction n generalizing w with
  | zero =>
    rw [space,Submodule.mem_bot] at h
    rw [h,map_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨y,hy,t,rfl⟩ := separate D x h
    rw [map_add,map_smul,← Module.End.mul_apply,← pow_succ']
    exact Submodule.add_mem _ (next D x _ (ih hy))
      (Submodule.smul_mem _ t (top_mem D x _))

theorem killed (zero : ∀ n : ℕ, f ((D^(n+1)) x) = 0)
    {n : ℕ} {w : E} (h : w ∈ space D x n) : f (D w) = 0 := by
  induction n generalizing w with
  | zero =>
    rw [space,Submodule.mem_bot] at h
    rw [h,map_zero,map_zero]
  | succ n ih =>
    obtain ⟨y,hy,t,rfl⟩ := separate D x h
    rw [map_add,map_smul,← Module.End.mul_apply,← pow_succ',map_add,map_smul,ih hy,zero,
      smul_zero,add_zero]

def represent (n : ℕ) : space D x n :=
  letI := finite D x n
  (InnerProductSpace.toDual ℂ (space D x n)).symm (f.comp (space D x n).subtypeL)

abbrev u (n : ℕ) : E := represent D x f n
abbrev inc (n : ℕ) : E := u D x f (n+1) - u D x f n

theorem mem (n : ℕ) : u D x f n ∈ space D x n := (represent D x f n).property

theorem value {n : ℕ} {w : E} (h : w ∈ space D x n) : ⟪u D x f n,w⟫_ℂ = f w := by
  letI := finite D x n
  change ⟪represent D x f n, (⟨w,h⟩ : space D x n)⟫_ℂ = _
  unfold represent
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

theorem self_re (w : E) : (⟪w,w⟫_ℂ).re = ‖w‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) w

theorem bound (n : ℕ) : ‖u D x f n‖ ≤ ‖f‖ := by
  have a := value D x f (mem D x f n)
  have b := (Complex.re_le_norm _).trans (f.le_opNorm (u D x f n))
  rw [← a,self_re] at b
  by_contra! h
  nlinarith [norm_nonneg f]

theorem inc_ortho {n : ℕ} {w : E} (hw : w ∈ space D x n) :
    ⟪inc D x f n,w⟫_ℂ = 0 := by
  rw [inc,inner_sub_left,value D x f (next D x n hw),value D x f hw,sub_self]

theorem increment (n : ℕ) :
    ⟪inc D x f n,u D x f (n+1)⟫_ℂ = (↑‖inc D x f n‖:ℂ)^2 := by
  have p : ⟪inc D x f n,inc D x f n⟫_ℂ = (↑‖inc D x f n‖:ℂ)^2 :=
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  rw [← p]
  conv_rhs => arg 2; unfold inc
  rw [inner_sub_right,inc_ortho D x f (mem D x f n),sub_zero]

theorem square (n : ℕ) :
    ‖inc D x f n‖^2 = ‖u D x f (n+1)‖^2 - ‖u D x f n‖^2 := by
  rw [inc,norm_sub_sq (𝕜 := ℂ),value D x f (next D x n (mem D x f n)),
    ← value D x f (mem D x f n),inner_self_eq_norm_sq]
  ring

theorem budget (n : ℕ) :
    ∑ i ∈ range n, ‖inc D x f i‖^2 ≤ ‖f‖^2 := by
  simp_rw [square]
  rw [sum_range_sub (fun j => ‖u D x f j‖^2)]
  exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) (bound D x f n) _)

end SectorGap.Defect
#print axioms SectorGap.Defect.value
#print axioms SectorGap.Defect.killed
#print axioms SectorGap.Defect.increment
#print axioms SectorGap.Defect.budget
