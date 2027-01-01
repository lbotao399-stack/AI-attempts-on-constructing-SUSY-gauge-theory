import TensorJets.Exactness

/-! # Prescribing arbitrary values solely on new columns -/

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
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields TotalJets
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ} {m k : ℕ}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {b : Raw →ₗ[ℂ] Label}

/-! Data solely on independent columns, with the exact dimension and symmetries. -/

/-- The independent subspace selected at a step of the filtration. -/
def fresh (n : ℕ) (p : Module.End ℂ Label) : Submodule ℂ Label :=
  Label.dim (n+2) ⊓ LinearMap.ker p

abbrev Samples (q : ℕ → Module.End ℂ Label) :=
  ∀ n, fresh n (q n) →ₗ[ℂ] Fam

/-- Only bounds on the prescribed inputs are needed. -/
structure LocalData (tr : Trajectory) (T : Samples q) : Prop where
  good : ∀ n V, OneMap.Good tr (n+2) (T n V)
  refl : ∀ n a, ∀ V W : fresh n (q n), W.val = lrefl a V.val → T n W = frefl a (T n V)
  par : ∀ n, ∀ V W : fresh n (q n), W.val = lpar V.val → T n W = fpar (T n V)

def Agrees (T : Samples q) (R : Renormalization tr) : Prop :=
  ∀ n, ∀ V : fresh n (q n), fam R V.val = T n V

def Fulfils (T : Samples q) (R : Renormalization tr) : Prop :=
  Compatible R ∧ OneMap.Covariant R ∧ Agrees T R

theorem necessary {T : Samples q} (h : Fulfils T R) : LocalData tr T := by
  refine ⟨fun n V => ?_,fun n a V W e => ?_,fun n V W e => ?_⟩
  · rw [← h.2.2]
    exact isRen_fam R _ _ V.property.1
  · rw [← h.2.2,← h.2.2,e,h.2.1.refl]
  rw [← h.2.2,← h.2.2,e,h.2.1.par]

theorem fresh_project (p : Module.End ℂ Label) (s : Split n p) :
    ∃ d : Label →ₗ[ℂ] fresh n p,
      (∀ V ∈ Label.dim (n+1), d V = 0) ∧
      (∀ V : fresh n p, d V.val = V) ∧
      (∀ a V, (d (lrefl a V)).val = lrefl a (d V).val) ∧
      (∀ V, (d (lpar V)).val = lpar (d V).val) := by
  obtain ⟨u,⟨g,f⟩,r,t⟩ := OneMap.exists_proj (n+2)
  let d : Label →ₗ[ℂ] fresh n p :=
    ((LinearMap.id - p) ∘ₗ u).codRestrict _ (by
      intro V
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
      exact ⟨(s.part (g V)).1,LinearMap.mem_ker.mpr (s.part (g V)).2⟩)
  have e (V : Label) : (d V).val = u V - p (u V) := rfl
  refine ⟨d,fun V h => ?_,fun V => ?_,fun a V => ?_,fun V => ?_⟩
  · apply Subtype.ext
    rw [e,f V (OneMap.dim_mono (Nat.le_succ _) h),s.old h,sub_self]
    rfl
  · apply Subtype.ext
    rw [e,f V V.property.1,show p V = 0 from V.property.2,sub_zero]
  · rw [e,e,r,s.refl,map_sub]
  rw [e,e,t,s.par,map_sub]

section
variable {T : Samples q}

/-! Local conditions are necessary and sufficient, with uniqueness. -/

theorem local_seed (sp : Splits q) (h : LocalData tr T) (n : ℕ) :
    ∃ R : Renormalization tr, OneMap.Covariant R ∧
      ∀ V : fresh n (q n), fam R V.val = T n V := by
  obtain ⟨d,low,fix,r,p⟩ := fresh_project _ (sp n)
  have a : IsRen tr (T n ∘ₗ d) := by
    intro m V v
    rw [LinearMap.comp_apply]
    by_cases e : m ≤ n + 1
    · rw [low V (OneMap.dim_mono e v),map_zero]
      exact zero_good _ _
    exact good_raise (h.good n (d V)) (by omega)
  obtain ⟨R,g⟩ := a.exists_ren
  refine ⟨R,⟨fun μ V => ?_,fun V => ?_⟩,fun V => ?_⟩
  · rw [g,LinearMap.comp_apply,LinearMap.comp_apply]
    exact h.refl _ μ _ _ (r μ V)
  · rw [g,LinearMap.comp_apply,LinearMap.comp_apply]
    exact h.par _ _ _ (p V)
  rw [g,LinearMap.comp_apply,fix]

theorem local_matches (g : ∀ n, ∀ V : fresh n (q n), fam (J (n+1)) V.val = T n V) :
    Matches q J R ↔ Agrees T R := by
  constructor
  · intro h n V
    rw [h.new n _ V.property.1 V.property.2,g n V]
  intro h
  constructor
  · intro V v
    rw [low_zero v (by decide),map_zero,map_zero]
  intro n V v u
  exact (h n ⟨V,v,u⟩).trans (g n ⟨V,v,u⟩).symm

theorem solve (sp : Splits q) (h : LocalData tr T) :
    ∃! R : Renormalization tr, Fulfils T R := by
  choose K c m using local_seed sp h
  let J := fun k => K (k-1)
  have u : Seeds J := fun _ => c _
  have e (R : Renormalization tr) : Fulfils T R ↔
      Compatible R ∧ OneMap.Covariant R ∧ Matches q J R :=
    and_congr_right' (and_congr_right' (local_matches (T := T) (J := J) m).symm)
  exact (existsUnique_congr e).mpr (complete_seeds sp u)

theorem solve_iff (sp : Splits q) (tr : Trajectory) (T : Samples q) :
    (∃! R : Renormalization tr, Fulfils T R) ↔ LocalData tr T :=
  ⟨fun h => necessary h.exists.choose_spec,solve sp⟩

end

#print axioms TensorJets.fresh
#print axioms TensorJets.Samples
#print axioms TensorJets.LocalData
#print axioms TensorJets.Agrees
#print axioms TensorJets.Fulfils
#print axioms TensorJets.necessary
#print axioms TensorJets.fresh_project
#print axioms TensorJets.local_seed
#print axioms TensorJets.local_matches
#print axioms TensorJets.solve
#print axioms TensorJets.solve_iff

end TensorJets
end
