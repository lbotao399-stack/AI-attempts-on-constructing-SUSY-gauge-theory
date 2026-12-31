import TargetReconstruction.Statements.Auxiliary

/-! # The adjoint on the Grassmann algebra exists and is unique -/

namespace TargetReconstruction
open Matrix Complex Paper
open scoped ComplexConjugate
noncomputable section
namespace Mirror

/-- The opposite algebra, where a scalar acts by its conjugate. -/
def Conj (N : ℕ+) := (Grassmann N)ᵐᵒᵖ

variable {N : ℕ+}

instance : Ring (Conj N) := inferInstanceAs (Ring (Grassmann N)ᵐᵒᵖ)
instance : Algebra ℂ (Conj N) := Algebra.compHom (Grassmann N)ᵐᵒᵖ (starRingEnd ℂ)

def up (x : Grassmann N) : Conj N := MulOpposite.op x
def down (x : Conj N) : Grassmann N := MulOpposite.unop x

lemma down_smul (z : ℂ) (x : Conj N) : down (z • x) = conj z • down x := rfl

/-- The adjoint on the generators. -/
def gen (l : Component N → ℂ) : Component N → ℂ := fun q => ∑ β, (-(chargeConj * gamma 3) q.2.1 β) * conj (l (mirrorGluinoSite q.1,β,q.2.2))

def lin (N : ℕ+) : (Component N → ℂ) →ₗ[ℂ] Conj N where
  toFun l := up (ExteriorAlgebra.ι ℂ (gen l))
  map_add' a b := by
    change up _ = up (ExteriorAlgebra.ι ℂ (gen a) + ExteriorAlgebra.ι ℂ (gen b))
    rw [← map_add]
    congr 2
    funext q
    simp only [gen, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' z a := by
    change up _ = up (conj z • ExteriorAlgebra.ι ℂ (gen a))
    rw [← map_smul]
    congr 2
    funext q
    simp only [gen, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

def hom (N : ℕ+) : Grassmann N →ₐ[ℂ] Conj N :=
  ExteriorAlgebra.lift ℂ ⟨lin N, fun m => congrArg up (ExteriorAlgebra.ι_sq_zero (R := ℂ) (gen m))⟩

lemma site_site (x : Paper.Lattice N) : mirrorGluinoSite (mirrorGluinoSite x) = x := by
  funext i
  by_cases h : i = 3
  · subst h; simp [mirrorGluinoSite]
  · simp [mirrorGluinoSite, h]

lemma gen_single (x : Paper.Lattice N) (α : Fin 4) (a : Fin 3) :
    gen (Pi.single (x,α,a) 1) = ∑ β, (-(chargeConj * gamma 3) β α) • (Pi.single (mirrorGluinoSite x,β,a) 1 : Component N → ℂ) := by
  funext ⟨y,γ,b⟩
  simp only [gen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have key (β : Fin 4) : (Pi.single (x,α,a) (1:ℂ) : Component N → ℂ) (mirrorGluinoSite y,β,b) = if y = mirrorGluinoSite x ∧ b = a then (if β = α then 1 else 0) else 0 := by
    have : mirrorGluinoSite y = x ↔ y = mirrorGluinoSite x := ⟨fun h => by rw [← h, site_site], fun h => by rw [h, site_site]⟩
    simp only [Pi.single_apply, Prod.mk.injEq, this]
    split_ifs <;> simp_all
  have key' (β : Fin 4) : (Pi.single (mirrorGluinoSite x,β,a) (1:ℂ) : Component N → ℂ) (y,γ,b) = if y = mirrorGluinoSite x ∧ b = a then (if γ = β then 1 else 0) else 0 := by
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  simp only [key, key']
  split_ifs <;> simp

theorem isMirror : IsMirror fun x : Grassmann N => down (hom N x) where
  add x y := by rw [map_add]; rfl
  smul z x := by rw [map_smul]; rfl
  one := by rw [map_one]; rfl
  mul x y := by rw [map_mul]; rfl
  gluino x α a := by
    have : hom N (Paper.gluino (x,α,a)) = up (ExteriorAlgebra.ι ℂ (gen (Pi.single (x,α,a) 1))) := ExteriorAlgebra.lift_ι_apply ℂ _ _ _
    rw [this, gen_single, map_sum]
    simp only [map_smul]
    rfl

end Mirror

variable {N : ℕ+}

/-- **The adjoint exists.** -/
theorem exists_mirror (N : ℕ+) : ∃ θ : Grassmann N → Grassmann N, IsMirror θ := ⟨_, Mirror.isMirror⟩

/-- **It is unique.** -/
theorem IsMirror.unique {θ θ' : Grassmann N → Grassmann N} (h : IsMirror θ) (h' : IsMirror θ') : θ = θ' := by
  have zero {η : Grassmann N → Grassmann N} (k : IsMirror η) : η 0 = 0 := by simpa using k.smul 0 0
  have sum {η : Grassmann N → Grassmann N} (k : IsMirror η) (f : Component N → Grassmann N) (s : Finset (Component N)) : η (∑ p ∈ s, f p) = ∑ p ∈ s, η (f p) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [zero k]
    | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, k.add, ih]
  have line {η : Grassmann N → Grassmann N} (k : IsMirror η) (l : Component N → ℂ) : η (ExteriorAlgebra.ι ℂ l) = ∑ p, conj (l p) • η (Paper.gluino p) := by
    classical
    conv_lhs => rw [show l = ∑ p, l p • (Pi.single p 1 : Component N → ℂ) by
      funext q; simp [Finset.sum_apply, Pi.single_apply], map_sum, sum k]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, k.smul]; rfl
  funext x
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, h.smul, h'.smul, h.one, h'.one]
  | ι l =>
    rw [line h, line h']
    exact Finset.sum_congr rfl fun ⟨x,α,a⟩ _ => by rw [h.gluino, h'.gluino]
  | mul a b ha hb => rw [h.mul, h'.mul, ha, hb]
  | add a b ha hb => rw [h.add, h'.add, ha, hb]

end
end TargetReconstruction
