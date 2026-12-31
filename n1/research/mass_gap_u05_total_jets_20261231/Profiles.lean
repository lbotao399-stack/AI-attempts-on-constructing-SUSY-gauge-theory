import DerivativeFields.Reflections
import GoT.Lib.Labels

/-! # Commuting profile insertions on arbitrary index lists -/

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
open GoT LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! Commuting insertions in derivative lists, including lists which are not sorted. -/

def put (μ : Fin 4) : List (Fin 4) ↪ List (Fin 4) where
  toFun := List.orderedInsert (· ≤ ·) (μ - 1)
  inj' := Function.LeftInverse.injective
    (g := fun γ => γ.erase (μ-1)) (fun γ => List.erase_orderedInsert _ γ)

theorem ordered_comm (a b : Fin 4) (γ : List (Fin 4)) :
    List.orderedInsert (· ≤ ·) a (List.orderedInsert (· ≤ ·) b γ) =
      List.orderedInsert (· ≤ ·) b (List.orderedInsert (· ≤ ·) a γ) := by
  rcases eq_or_ne a b with e|e
  · rw [e]
  induction γ with
  | nil =>
    simp only [List.orderedInsert]
    split_ifs <;> first | rfl | omega
  | cons c γ ih =>
    simp only [List.orderedInsert]
    split_ifs <;> simp only [List.orderedInsert] <;> split_ifs <;>
      first | rfl | omega | exact congrArg (c :: ·) ih

theorem put_comm (μ ν : Fin 4) (γ : List (Fin 4)) :
    put μ (put ν γ) = put ν (put μ γ) := ordered_comm _ _ γ

theorem put_perm (μ : Fin 4) (γ : List (Fin 4)) :
    (put μ γ).Perm (snoc μ γ) :=
  (List.perm_orderedInsert (· ≤ ·) (μ-1) γ).trans (List.perm_append_singleton _ _).symm

theorem profile_perm {δ : List (Fin 4)} (e : γ.Perm δ) (f : Test) :
    profile γ f = profile δ f := by
  unfold profile
  exact e.foldr_eq' (fun x _ y _ g => dt_comm (y+1) (x+1) g) f

theorem profile_put (μ : Fin 4) (γ : List (Fin 4)) (f : Test) :
    profile (put μ γ) f = profile γ (dt μ f) :=
  (profile_perm (put_perm μ γ) f).trans (profile_snoc μ γ f)

/-! Exactly commuting signed shifts on coefficient families. -/

def push (μ : Fin 4) : Module.End ℂ Fam where
  toFun F i N := (F i N).embDomain (put μ)
  map_add' F G := by
    funext i N
    exact Finsupp.embDomain_add _ _ _
  map_smul' c F := by
    funext i N
    ext1 δ
    change ((c • F i N).embDomain (put μ)) δ = c • ((F i N).embDomain (put μ)) δ
    by_cases h : δ ∈ Set.range (put μ)
    · obtain ⟨γ,rfl⟩ := h
      rw [Finsupp.embDomain_apply, Finsupp.embDomain_apply, Finsupp.smul_apply]
    rw [Finsupp.embDomain_notin_range _ _ _ h, Finsupp.embDomain_notin_range _ _ _ h, smul_zero]

theorem push_at (μ : Fin 4) (F : Fam) (i N : ℕ) (γ : List (Fin 4)) :
    push μ F i N (put μ γ) = F i N γ := Finsupp.embDomain_apply _ _ _

theorem push_miss (F : Fam) (i N : ℕ) (h : γ ∉ Set.range (put μ)) :
    push μ F i N γ = 0 := Finsupp.embDomain_notin_range _ _ _ h

theorem push_comm (μ ν : Fin 4) (F : Fam) :
    push μ (push ν F) = push ν (push μ F) := by
  funext i N
  change ((F i N).embDomain (put ν)).embDomain (put μ) =
    ((F i N).embDomain (put μ)).embDomain (put ν)
  have e : ⇑(put μ) ∘ put ν = ⇑(put ν) ∘ put μ := funext (put_comm μ ν)
  simp only [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, e]

def S (μ : Fin 4) : Module.End ℂ Fam := (-1 : ℂ) • push μ

theorem S_comm (μ ν : Fin 4) (F : Fam) :
    S μ (S ν F) = S ν (S μ F) := by
  simp only [S, LinearMap.smul_apply, map_smul, push_comm μ ν]

theorem S_injective (μ : Fin 4) : Injective (S μ) := by
  intro U V h
  change (-1 : ℂ) • push μ U = (-1 : ℂ) • push μ V at h
  have e : push μ U = push μ V := smul_right_injective Fam (show (-1:ℂ) ≠ 0 by norm_num) h
  funext i N
  exact Finsupp.embDomain_injective (put μ) (congrFun (congrFun e i) N)

end

section
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! The insertion preserves both coefficient bounds and the signed axial actions. -/

theorem put_length (μ : Fin 4) (γ : List (Fin 4)) : (put μ γ).length = γ.length+1 :=
  (put_perm μ γ).length_eq.trans (snoc_length μ γ)

theorem push_good (μ : Fin 4) (h : OneMap.Good tr n F) :
    OneMap.Good tr (n + 2) (push μ F) := by
  constructor
  · intro i N γ
    by_cases e : γ ∈ Set.range (put μ)
    · obtain ⟨l, rfl⟩ := e
      rw [push_at, put_length, show n + 2 - 2 * (l.length + 1) = n - 2 * l.length by omega]
      exact h.1 i N l
    rw [push_miss F i N e]
    exact zero_mem _
  intro γ l ε he
  by_cases e : γ ∈ Set.range (put μ)
  · obtain ⟨a, rfl⟩ := e
    obtain ⟨C, hc⟩ := h.2 a l ε he
    refine ⟨C, fun i N => ?_⟩
    rw [push_at, put_length, Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      show (n : ℝ) + 2 - 2 * ((a.length : ℝ) + 1) = (n : ℝ) - 2 * a.length by ring]
    exact hc i N
  refine ⟨0, fun i N => ?_⟩
  simp [push_miss F i N e, coeff]


theorem S_good (μ : Fin 4) (h : OneMap.Good tr n F) :
    OneMap.Good tr (n + 2) (S μ F) :=
  OneMap.Good.smul (-1) (push_good μ h)

theorem sign_put (μ a : Fin 4) (γ : List (Fin 4)) :
    sign a (put μ γ) = eps μ a * sign a γ := by
  rw [← sign_snoc, sign, sign, (put_perm μ γ).count_eq]

theorem push_par (μ : Fin 4) (F : Fam) : fpar (push μ F) = push μ (fpar F) := by
  funext i N
  ext1 γ
  rw [fpar_apply]
  by_cases e : γ ∈ Set.range (put μ)
  · obtain ⟨l, rfl⟩ := e
    rw [push_at, push_at, fpar_apply]
  rw [push_miss _ _ _ e, push_miss _ _ _ e, map_zero]

theorem push_refl (μ a : Fin 4) (F : Fam) :
    frefl a (push μ F) = eps μ a • push μ (frefl a F) := by
  funext i N
  ext1 γ
  simp only [Pi.smul_apply, Finsupp.smul_apply, frefl_apply]
  by_cases e : γ ∈ Set.range (put μ)
  · obtain ⟨l, rfl⟩ := e
    rw [push_at, push_at, frefl_apply, sign_put, smul_smul]
  rw [push_miss _ _ _ e, push_miss _ _ _ e, map_zero, smul_zero, smul_zero]

theorem S_par (μ : Fin 4) (F : Fam) : fpar (S μ F) = S μ (fpar F) := by
  simp only [S, LinearMap.smul_apply, map_smul, push_par]

theorem S_refl (μ a : Fin 4) (F : Fam) :
    frefl a (S μ F) = eps μ a • S μ (frefl a F) := by
  simp only [S, LinearMap.smul_apply, LinearMap.map_smulₛₗ, map_neg, map_one,
    push_refl, smul_comm (eps μ a)]

end

#print axioms TotalJets.put
#print axioms TotalJets.ordered_comm
#print axioms TotalJets.put_comm
#print axioms TotalJets.put_perm
#print axioms TotalJets.profile_perm
#print axioms TotalJets.profile_put
#print axioms TotalJets.push
#print axioms TotalJets.push_at
#print axioms TotalJets.push_miss
#print axioms TotalJets.push_comm
#print axioms TotalJets.S
#print axioms TotalJets.S_comm
#print axioms TotalJets.S_injective
#print axioms TotalJets.put_length
#print axioms TotalJets.push_good
#print axioms TotalJets.S_good
#print axioms TotalJets.sign_put
#print axioms TotalJets.push_par
#print axioms TotalJets.push_refl
#print axioms TotalJets.S_par
#print axioms TotalJets.S_refl

end TotalJets
end
