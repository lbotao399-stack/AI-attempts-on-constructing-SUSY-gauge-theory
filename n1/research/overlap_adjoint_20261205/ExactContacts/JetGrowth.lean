import ExactContacts.JetPacked
import FieldBasis.Basis

/-!
# Extending the independent columns

Take an arbitrary reflection and parity covariant assignment at
every new level. Only its independent inputs are used. The whole
solution then has sorted support and the signed shift law.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open TotalJets TensorJets
namespace ExactContacts.Jet

theorem propagate {C : Label → Prop} (z : C 0)
    (add : ∀ V W, C V → C W → C (V+W)) (mul : ∀ (c : ℂ) V, C V → C (c • V))
    (initial : ∀ n V, V ∈ fresh n (old n) → C V)
    (step : ∀ μ V, C V → C (D μ V)) (V : Label) : C V := by
  let L : Submodule ℂ Label := ⟨⟨⟨C,fun {V W} => add V W⟩,z⟩,mul⟩
  obtain ⟨n,h⟩ := LatticeDag.OneMap.exists_dim V
  exact FieldBasis.propagate split (fun _ => L) (fun _ _ _ => le_rfl)
    (fun k => initial k) (fun _ μ => step μ) n h

theorem shifted_sorted {F : Fam} (h : ∀ i N, Sorted (F i N)) (μ : Fin 4) (i N : ℕ) :
    Sorted (S μ F i N) := by
  intro γ a
  have e : push μ F i N γ ≠ 0 := by
    intro u
    apply Finsupp.mem_support_iff.mp a
    change ((-1:ℂ) • push μ F i N) γ = 0
    rw [Finsupp.smul_apply,u,smul_zero]
  obtain ⟨δ,rfl⟩ : γ ∈ Set.range (put μ) := by_contra fun t => e (push_miss F i N t)
  rw [push_at] at e
  change sort (List.orderedInsert (· ≤ ·) (μ-1) δ) = _
  rw [sort_eq (List.perm_orderedInsert (· ≤ ·) (μ-1) δ),sort_cons,
    h i N δ (Finsupp.mem_support_iff.mpr e)]
  rfl

variable {tr : Trajectory} (J : ℕ → Renormalization tr) (b : Seeds J)

def tables (J : ℕ → Renormalization tr) := fun n => packed (J n)

include b in
theorem exists_sorted : ∃! R, Compatible R ∧ Covariant R ∧ Matches old (tables J) R :=
  complete_seeds split (fun n => packed_covariant (b n))

def completion (b : Seeds J) := (exists_sorted J b).exists.choose

theorem extension (b : Seeds J) :
    Compatible (completion J b) ∧ Covariant (completion J b) ∧ Matches old (tables J) (completion J b) :=
  (exists_sorted J b).exists.choose_spec

theorem at_origin {n : ℕ} {V : Label} (v : V ∈ fresh n (old n)) :
    fam (completion J b) V = fam (packed (J (n+1))) V :=
  (extension J b).2.2.new n V v.1 v.2

theorem sorted_all (V : Label) (i N : ℕ) : Sorted ((completion J b).ren i N V) := by
  suffices u : ∀ V i N, Sorted (fam (completion J b) V i N) from u V i N
  refine propagate (C := fun V => ∀ i N, Sorted (fam (completion J b) V i N)) ?_ ?_ ?_ ?_ ?_
  · intro i N γ h
    simp at h
  · intro V W a c i N γ h
    rw [map_add] at h
    rcases Finset.mem_union.mp (Finsupp.support_add h) with v|w
    · exact a i N γ v
    exact c i N γ w
  · intro z V e i N γ h
    rw [map_smul] at h
    exact e i N γ (Finsupp.support_smul h)
  · intro n V v i N
    rw [at_origin J b v]
    exact collected _
  intro μ V u i N
  rw [(extension J b).1 μ V]
  exact shifted_sorted u μ i N

end ExactContacts.Jet
