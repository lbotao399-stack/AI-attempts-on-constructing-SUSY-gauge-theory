import Mathlib.Order.Filter.Germ.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Complex.Basic

open Filter
open scoped BigOperators

namespace XuGap

noncomputable def actualRadialGermMap : (ℝ → ℂ) →ₗ[ℂ] Germ (atTop : Filter ℝ) ℂ where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' c f := Germ.coe_smul c f

theorem actualFiniteRadialGermBasis {ι : Type*} [Fintype ι] (f : ι → ℝ → ℂ) :
    ∃ n : ℕ, ∃ a : Fin n → ι → ℂ, ∃ b : ι → Fin n → ℂ,
      (∀ i, ∀ᶠ t in atTop,
        f i t = ∑ j, b i j * (∑ k, a j k * f k t)) ∧
      (∀ d : Fin n → ℂ,
        (∀ᶠ t in atTop, (∑ j, d j * (∑ k, a j k * f k t)) = 0) →
        ∀ j, d j = 0) := by
  classical
  let L : (ι → ℂ) →ₗ[ℂ] Germ (atTop : Filter ℝ) ℂ :=
    { toFun := fun a => ∑ k, a k • actualRadialGermMap (f k)
      map_add' := by
        intro a b
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        simp [mul_smul, Finset.smul_sum] }
  let R := LinearMap.range L
  let B := Module.finBasis ℂ R
  let n := Module.finrank ℂ R
  have hpre : ∀ j : Fin n, ∃ a : ι → ℂ, L a = (B j : Germ (atTop : Filter ℝ) ℂ) :=
    fun j => (B j).property
  choose a ha using hpre
  have hmem : ∀ i, actualRadialGermMap (f i) ∈ R := by
    intro i
    use Pi.single i 1
    simp [L, Pi.single_apply, ite_smul, Finset.sum_ite_eq']
  let v : ι → R := fun i => ⟨actualRadialGermMap (f i), hmem i⟩
  let b : ι → Fin n → ℂ := fun i j => B.repr (v i) j
  let c : Fin n → ℝ → ℂ := fun j => ∑ k, a j k • f k
  have hc : ∀ j : Fin n, actualRadialGermMap (c j) = (B j : Germ (atTop : Filter ℝ) ℂ) := by
    intro j
    simpa [c, map_sum, map_smul, L] using ha j
  refine ⟨n, a, b, ?_, ?_⟩
  · intro i
    have h : actualRadialGermMap (f i) =
        actualRadialGermMap (∑ j, b i j • c j) := by
      rw [map_sum]
      simp only [map_smul, hc]
      have e := congrArg (fun x : R => (x : Germ (atTop : Filter ℝ) ℂ)) (B.sum_repr (v i))
      simpa [b, v] using e.symm
    exact (Germ.coe_eq.mp h).mono (fun t ht => by
      simpa [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ht)
  · intro d hd j
    have h : actualRadialGermMap (∑ j, d j • c j) = 0 := by
      change ((∑ j, d j • c j : ℝ → ℂ) : Germ (atTop : Filter ℝ) ℂ) = 0
      rw [← Germ.coe_zero]
      apply Germ.coe_eq.mpr
      exact hd.mono (fun t ht => by
        simpa [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ht)
    rw [map_sum] at h
    simp only [map_smul, hc] at h
    have e : ∑ j, d j • B j = (0 : R) := by
      apply Subtype.ext
      simpa using h
    have e' := congrArg (fun x : R => (B.repr x : Fin n → ℂ)) e
    change (B.repr (∑ i, d i • B i) : Fin n → ℂ) = (B.repr 0 : Fin n → ℂ) at e'
    rw [B.repr_sum_self, map_zero] at e'
    exact congrFun e' j

#print axioms XuGap.actualFiniteRadialGermBasis
end XuGap
