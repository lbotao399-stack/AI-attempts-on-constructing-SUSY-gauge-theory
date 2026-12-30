import PhysicalSector.LinearRead
import LatticeDag.Split.Ring.FreeModel

/-! Read the finite Grassmann algebra in the free superalgebra, keeping
the order of every odd factor. No choice of a monomial basis is needed. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

theorem even_central (w : Lett) (x : Alg) : Commute x (ev w) := by
  induction x using LatticeDag.RingSplit.FreeModel.ind with
  | c r => exact Algebra.commutes _ _
  | e u => exact ev_ev _ _
  | o u => exact (ev_od _ _).symm
  | m x y hx hy => exact hx.mul_left hy
  | a x y hx hy => exact hx.add_left hy

theorem odd_square (w : Lett) : (od w * od w : Alg) = 0 := by
  have h : (2:ℂ) • (od w * od w : Alg) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (od_od w w)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

def grassmannRead {n : ℕ} (w : Fin n → Lett) : Smooth.Grassmann n →ₐ[ℂ] Alg :=
  ExteriorAlgebra.lift ℂ ⟨od ∘ₗ ∑ j, (LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ).smulRight (w j),
    fun _ => odd_square _⟩

theorem grassmannRead_generator {n : ℕ} (w : Fin n → Lett) (z : Fin n → ℂ) :
    grassmannRead w (ExteriorAlgebra.ι ℂ z) = od (∑ j, z j • w j) := by
  simp only [grassmannRead, ExteriorAlgebra.lift_ι_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

def oddRead {n : ℕ} (u : Fin n → Fin 4 → R4 → Fin 3 → ℂ) (w : Fin n → Lett)
    (b : Factor) : Alg :=
  od (∑ j, weylJet (u j) b • w j)

theorem read_free (p : Raw)
    (h : ∀ Φ : Smooth, Φ.Free → FreeAlgebra.lift ℂ (stripped Φ 0) p = 0)
    {n : ℕ} {u : Fin n → Fin 4 → R4 → Fin 3 → ℂ} (hu : ∀ i, Weyl (u i)) (w : Fin n → Lett)
    {A : Fin 4 → R4 → Fin 3 → ℝ} (hA : Maxwell A) :
    FreeAlgebra.lift ℂ (fun b => algebraMap ℂ Alg (gaugeJet A b) + oddRead u w b) p = 0 := by
  let Φ := onShell A hA u hu
  have e : (grassmannRead w).comp (FreeAlgebra.lift ℂ (stripped Φ 0)) =
      FreeAlgebra.lift ℂ (fun b => algebraMap ℂ Alg (gaugeJet A b) + oddRead u w b) := by
    ext b
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, stripped_zero, map_add, AlgHom.commutes]
    exact congrArg (algebraMap ℂ Alg (gaugeJet A b) + ·)
      (grassmannRead_generator w (fun i => weylJet (u i) b))
  rw [← e, AlgHom.comp_apply, h Φ (onShell_free hA hu), map_zero]

#print axioms PhysicalSector.even_central
#print axioms PhysicalSector.odd_square
#print axioms PhysicalSector.grassmannRead
#print axioms PhysicalSector.grassmannRead_generator
#print axioms PhysicalSector.oddRead
#print axioms PhysicalSector.read_free
end PhysicalSector
