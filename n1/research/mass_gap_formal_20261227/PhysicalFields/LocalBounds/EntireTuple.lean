import LocalBounds.EntireFields
/-! Entire vector families can be continued along finite lists.
The extra constant coordinate permits affine constraints without
introducing a norm on the space of polynomial fields. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {x y : V} {f g : ℂ → V} {z : Z}

theorem Compose.entire_tuple {ι : Type} [Fintype ι] (F : ℂ → ι → V)
    (a : ∀ i, entireFields (fun u => F u i)) : entireFields F := by
  classical
  let L (i : ι) := LinearMap.single ℂ (fun _ : ι => V) i
  have h := entire_sum Finset.univ (fun i u => L i (F u i)) fun i => entire_map (L i) (a i)
  have e : (fun u => ∑ i, L i (F u i)) = F := by
    funext u j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · exact Pi.single_eq_same j _
    · intro i _ hi
      exact Pi.single_eq_of_ne hi.symm _
    · simp
  rw [e] at h
  exact h

theorem Compose.entire_affine (a : entireFields f) :
    entireFields (fun u => ((1 : ℂ),f u)) := by
  have h := entire_add (entire_const ((1 : ℂ),(0:V)))
    (entire_map (LinearMap.inr ℂ ℂ V) a)
  simpa only [LinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using h

theorem Compose.entire_operator {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (F : ℂ → E →ₗ[ℂ] V)
    (h : ∀ x, entireFields (fun u => F u x)) : entireFields F := by
  let b := Module.finBasis ℂ E
  let C (i : Fin (Module.finrank ℂ E)) : V →ₗ[ℂ] (E →ₗ[ℂ] V) :=
    { toFun := fun v => (b.coord i).smulRight v
      map_add' := by intro v w; ext; simp [smul_add]
      map_smul' := by intro c v; ext; simp [smul_comm c] }
  have e : (fun u => ∑ i, C i (F u (b i))) = F := by
    funext u
    ext x
    have a := congrArg (F u) (b.sum_repr x)
    simp only [map_sum,map_smul] at a
    rw [LinearMap.sum_apply]
    exact a
  have h' := entire_sum Finset.univ (fun i u => C i (F u (b i))) fun i =>
    entire_map (C i) (h (b i))
  rw [e] at h'
  exact h'

#print axioms XuGap.Compose.entire_tuple
#print axioms XuGap.Compose.entire_affine
#print axioms XuGap.Compose.entire_operator
end XuGap
