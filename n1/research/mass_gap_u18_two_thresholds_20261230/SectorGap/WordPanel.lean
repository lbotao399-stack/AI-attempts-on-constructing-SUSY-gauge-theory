import SectorGap.FiniteRank

/-!
# Finite tests of descent to a common quotient

A panel has d measured columns and as many further directions as the
codimension. The latter need not be chosen in the unknown kernel.
The tests are exact in the limit. No invertibility at small cutoffs
is required.
-/

noncomputable section
namespace SectorGap.Handoff
open Module

structure Panel (V I : Type*) [AddCommGroup V] [Module ℂ V] (d : ℕ) where
  probe : Fin d → I
  x : Fin d → V
  extra : Fin (finrank ℂ V - d) → V
  generate : ∀ v, ∃ (a : Fin d → ℂ) (b : Fin (finrank ℂ V - d) → ℂ),
    v = (∑ j, a j • x j) + ∑ j, b j • extra j

variable {V I : Type*} [AddCommGroup V] [Module ℂ V]
  {d : ℕ} (T : Panel V I d) (A : I → V →ₗ[ℂ] ℂ)

namespace Panel

def Dual : Prop :=
  ∀ i j, A (T.probe i) (T.x j) = if i = j then 1 else 0

def sample : V →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi fun j => A (T.probe j)

def expand (v : V) : V := ∑ j, A (T.probe j) v • T.x j

def model (p : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ :=
  ∑ j, p (T.x j) • A (T.probe j)

theorem model_apply (p : V →ₗ[ℂ] ℂ) (v : V) :
    T.model A p v = ∑ j, p (T.x j) * A (T.probe j) v := by
  simp [model,LinearMap.sum_apply]

theorem model_expand (p : V →ₗ[ℂ] ℂ) (v : V) :
    T.model A p v = p (T.expand A v) := by
  rw [model_apply, expand, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

variable {T A}

theorem Dual.decode (h : T.Dual A) (c : Fin d → ℂ) :
    T.sample A (∑ j, c j • T.x j) = c := by
  funext i
  change A (T.probe i) _ = _
  simp [map_sum, h i]

theorem Dual.project (h : T.Dual A) (v : V) :
    T.sample A (v - T.expand A v) = 0 := by
  rw [map_sub,expand,h.decode]
  exact sub_self _

theorem Dual.full (h : T.Dual A) : Function.Surjective (T.sample A) :=
  fun c => ⟨_,h.decode c⟩

theorem Dual.anchor (h : T.Dual A) (p : V →ₗ[ℂ] ℂ) (j : Fin d) :
    p (T.x j) = T.model A p (T.x j) := by
  rw [model_apply]
  rw [Finset.sum_eq_single j]
  · rw [h j j, if_pos rfl, mul_one]
  · intro b _ hbj
    rw [h b j, if_neg hbj, mul_zero]
  · simp

theorem Dual.extend (h : T.Dual A) (p : V →ₗ[ℂ] ℂ)
    (e : ∀ j, p (T.extra j) = T.model A p (T.extra j)) :
    p = T.model A p := by
  apply LinearMap.ext
  intro v
  obtain ⟨a,b,rfl⟩ := T.generate v
  simp only [map_add,map_sum,map_smul,h.anchor p,e]

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {π : V →ₗ[ℂ] W}
  [FiniteDimensional ℂ V]

theorem Dual.joint (h : T.Dual A)
    (zero : ∀ v, π v = 0 → ∀ i, A i v = 0)
    (rank : d + finrank ℂ (LinearMap.ker π) = finrank ℂ V) :
    LinearMap.ker π = LinearMap.ker (T.sample A) := by
  have sub : LinearMap.ker π ≤ LinearMap.ker (T.sample A) :=
    fun v hv => LinearMap.mem_ker.mpr (funext fun k => zero v (LinearMap.mem_ker.mp hv) _)
  have dim := (T.sample A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h.full,finrank_top,finrank_pi,Fintype.card_fin] at dim
  exact Submodule.eq_of_le_of_finrank_eq sub (by omega)

theorem Dual.descent (h : T.Dual A)
    (zero : ∀ v, π v = 0 → ∀ i, A i v = 0)
    (rank : d + finrank ℂ (LinearMap.ker π) = finrank ℂ V)
    (p : V →ₗ[ℂ] ℂ) (hp : ∀ v, π v = 0 → p v = 0) : p = T.model A p := by
  apply LinearMap.ext
  intro v
  have e : v - T.expand A v ∈ LinearMap.ker π := by
    rw [h.joint zero rank]
    exact h.project v
  rw [model_expand, ← sub_eq_zero, ← map_sub]
  exact hp _ e

omit [FiniteDimensional ℂ V] in
theorem descent_of_fit (p : V →ₗ[ℂ] ℂ) (fit : p = T.model A p)
    (zero : ∀ v, π v = 0 → ∀ i, A i v = 0) :
    ∀ v, π v = 0 → p v = 0 := by
  intro v hv
  rw [fit, model_apply]
  simp [zero v hv]

end Panel
end SectorGap.Handoff

#print axioms SectorGap.Handoff.Panel.model_apply
#print axioms SectorGap.Handoff.Panel.model_expand
#print axioms SectorGap.Handoff.Panel.Dual.decode
#print axioms SectorGap.Handoff.Panel.Dual.project
#print axioms SectorGap.Handoff.Panel.Dual.full
#print axioms SectorGap.Handoff.Panel.Dual.anchor
#print axioms SectorGap.Handoff.Panel.Dual.extend
#print axioms SectorGap.Handoff.Panel.Dual.joint
#print axioms SectorGap.Handoff.Panel.Dual.descent
#print axioms SectorGap.Handoff.Panel.descent_of_fit
