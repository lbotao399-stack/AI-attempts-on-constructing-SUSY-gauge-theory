import TotalJets.Charge
import TotalJets.Relations

/-! # A homotopy for the leading relations -/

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
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! Normal ordering without a basis for the algebra of gauge invariants. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


def Euler : Module.End ℂ Label := ∑ μ, D μ ∘ₗ K μ

theorem Euler_apply (V : Label) : Euler V = ∑ μ, D μ (K μ V) := by
  simp only [Euler,LinearMap.sum_apply,LinearMap.comp_apply]

theorem Euler_D (μ : Fin 4) (V : Label) :
    Euler (D μ V) = D μ (Euler V) + D μ (charge V) := by
  rw [Euler_apply, Euler_apply, map_sum]
  simp only [K_D, map_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => D_comm a μ (K a V)
  rw [Finset.sum_eq_single μ]
  · rw [if_pos rfl]
  · intro a _ ha
    rw [if_neg (Ne.symm ha),map_zero]
  simp

def normal : ℕ → Module.End ℂ Label
  | 0 => LinearMap.id
  | r + 1 => (Euler - (r:ℂ) • charge) ∘ₗ normal r

theorem normal_step (r : ℕ) (V : Label) :
    normal (r + 1) V = Euler (normal r V) - (r : ℂ) • charge (normal r V) := by
  rw [normal]
  rfl

theorem normal_sum (r : ℕ) (V : Label) :
    normal (r+1) V = ∑ μ, D μ (normal r (K μ V)) := by
  induction r generalizing V with
  | zero =>
    rw [normal_step, Nat.cast_zero, zero_smul, sub_zero, Euler_apply]
    rfl
  | succ r ih =>
    rw [normal_step (r+1), ih V, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Euler_D,charge_D,normal_step r, map_sub,map_smul,Nat.cast_succ,
      add_smul,one_smul]
    abel

theorem normal_vanish (hV : V ∈ Label.dim n) (e : n ≤ 2*r) : normal r V = 0 := by
  induction r generalizing V n with
  | zero =>
    rw [low_zero hV (by omega),map_zero]
  | succ r ih =>
    rw [normal_sum]
    exact Finset.sum_eq_zero fun μ _ => by
      rw [ih (K_level μ hV) (by omega),map_zero]

/-! Scalar endomorphisms acting componentwise on currents. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}
variable {G : Module.End ℂ Label}


def each (G : Module.End ℂ Label) : Module.End ℂ Current where
  toFun U μ := G (U μ)
  map_add' U W := by funext μ; exact map_add G (U μ) (W μ)
  map_smul' c U := by funext μ; exact map_smul G c (U μ)

theorem each_apply (G : Module.End ℂ Label) (U : Current) (μ : Fin 4) :
    each G U μ = G (U μ) := rfl

theorem each_single (G : Module.End ℂ Label) (μ : Fin 4) (V : Label) :
    each G (Pi.single μ V) = Pi.single μ (G V) := by
  funext a
  rw [each_apply]
  by_cases e : a = μ
  · subst a
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, map_zero]

theorem each_charge (h : U ∈ vec n) : each charge U ∈ vec n :=
  mem_vec.mpr fun μ => charge_level (mem_vec.mp h μ)

theorem charge_div (U : Current) :
    divD (each charge U) = charge (divD U) := by
  simp only [divD_apply,map_sum,each_apply,charge_D]

theorem charge_rel (h : U ∈ relations n) : each charge U ∈ relations n := by
  refine ⟨each_charge h.1, ?_⟩
  change divD (each charge U) ∈ Label.dim (n+1)
  rw [charge_div]
  exact charge_level h.2

theorem charge_gen (h : U ∈ generated n) : each charge U ∈ generated n := by
  induction h using Submodule.span_induction with
  | mem W hw =>
    apply Submodule.subset_span
    rcases hw with ⟨m,hm,hW⟩ | ⟨m,hm,V,hV,μ,ν,rfl⟩
    · exact Or.inl ⟨m,hm,each_charge hW⟩
    refine Or.inr ⟨m,hm,_,charge_level hV,μ,ν,?_⟩
    rw [curl,curl,map_sub,each_single,each_single,charge_D,charge_D]
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

/-! Explicit Koszul homotopy in degree one. The species counted by the Euler term is the gluino. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


def reduced (U : Current) : Current := fun μ => K μ (divD U)

def boundary (U : Current) : Current := ∑ μ, ∑ ν, curl μ ν (K ν (U μ))

theorem commute_sum (μ : Fin 4) (U : Current) :
    reduced U μ = (∑ ν, D ν (K μ (U ν))) + charge (U μ) := by
  simp only [reduced, divD_apply,map_sum,K_D,Finset.sum_add_distrib]
  simp

theorem contract_first (U : Current) (a : Fin 4) :
    (∑ μ, ∑ ν, (Pi.single μ (D ν (K ν (U μ))) : Current) a) = Euler (U a) := by
  simp only [Pi.single_apply, ← Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp [Euler_apply]

theorem contract_second (U : Current) (a : Fin 4) :
    (∑ μ, ∑ ν, (Pi.single ν (D μ (K ν (U μ))) : Current) a) =
      ∑ μ, D μ (K a (U μ)) := by
  simp [Pi.single_apply]

theorem homotopy (U : Current) :
    each Euler U + each charge U = boundary U + reduced U := by
  funext a
  simp only [boundary,curl,Finset.sum_apply,Pi.sub_apply,Finset.sum_sub_distrib,
    Pi.add_apply,each_apply,contract_first,contract_second,commute_sum]
  abel

/-! All boundary terms land in the required filtration, including the first two exceptional weights. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


theorem reduced_gen (h : U ∈ relations n) : reduced U ∈ generated n := by
  cases n with
  | zero =>
    have e : divD U = 0 := low_zero (n := 1) h.2 (by decide)
    have z : reduced U = 0 := funext fun μ => by rw [reduced,e,map_zero,Pi.zero_apply]
    rw [z]
    exact zero_mem _
  | succ m =>
    refine Submodule.subset_span (Or.inl ⟨m,Nat.lt_succ_self _,mem_vec.mpr fun μ => ?_⟩)
    exact OneMap.dim_mono (by omega : m+1+1-2 ≤ m) (K_level μ h.2)

theorem boundary_gen (h : U ∈ relations n) : boundary U ∈ generated n := by
  unfold boundary
  refine Submodule.sum_mem _ fun μ _ => Submodule.sum_mem _ fun ν _ => ?_
  have v := mem_vec.mp (show U ∈ vec n from h.1) μ
  by_cases hn : 2 ≤ n
  · exact Submodule.subset_span
      (Or.inr ⟨n-2,Nat.sub_add_cancel hn |>.le,_,K_level ν v,μ,ν,rfl⟩)
  rw [low_zero v (by omega),map_zero,curl,map_zero,map_zero]
  simp

theorem Euler_gen (h : U ∈ relations n) :
    each Euler U + each charge U ∈ generated n := by
  rw [homotopy]
  exact add_mem (boundary_gen h) (reduced_gen h)

theorem Euler_rel (h : U ∈ relations n) : each Euler U ∈ relations n := by
  have g := sub_mem (generated_le n (Euler_gen h)) (charge_rel h)
  rwa [add_sub_cancel_right] at g

/-! Normal ordering forces nilpotence of the gluino number on the leading obstruction. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


theorem normal_charge (r : ℕ) (V : Label) :
    normal r (charge V) = charge (normal r V) := by
  induction r generalizing V with
  | zero => rfl
  | succ r ih =>
    simp only [normal_sum, map_sum,charge_D,← charge_K]
    exact Finset.sum_congr rfl fun μ _ => by rw [ih]

theorem normal_rel_step (r : ℕ) (U : Current) :
    each (normal (r + 1)) U =
      each Euler (each (normal r) U) - (r:ℂ) • each charge (each (normal r) U) := by
  funext a
  exact normal_step r _

theorem normal_rel (h : U ∈ relations n) (r : ℕ) : each (normal r) U ∈ relations n := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [normal_rel_step]
    exact sub_mem (Euler_rel ih) (Submodule.smul_mem _ _ (charge_rel ih))

theorem normal_cancel (h : U ∈ relations n) (g : each (normal (r+1)) U ∈ generated n) :
    each (normal r) (each charge U) ∈ generated n := by
  have u := sub_mem (Euler_gen (normal_rel h r)) g
  rw [normal_rel_step] at u
  have e : ((r:ℂ)+1) • each (normal r) (each charge U) ∈ generated n := by
    convert u using 1
    funext μ
    simp only [each_apply, Pi.smul_apply,Pi.add_apply,Pi.sub_apply,normal_charge,
      add_smul,one_smul]
    abel
  have nonzero : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have ee := Submodule.smul_mem _ ((r:ℂ)+1)⁻¹ e
  rwa [inv_smul_smul₀ nonzero] at ee

theorem normal_nil (h : U ∈ relations n) (r : ℕ)
    (g : each (normal r) U ∈ generated n) : (each charge)^[r] U ∈ generated n := by
  induction r generalizing U with
  | zero => exact g
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih (charge_rel h) (normal_cancel h g)

theorem nilpotent (h : U ∈ relations n) : (each charge)^[n] U ∈ generated n := by
  apply normal_nil h n
  have e : each (normal n) U = 0 := by
    funext μ
    exact normal_vanish (mem_vec.mp (show U ∈ vec n from h.1) μ) (by omega)
  rw [e]
  exact zero_mem _

#print axioms TotalJets.Euler
#print axioms TotalJets.Euler_apply
#print axioms TotalJets.Euler_D
#print axioms TotalJets.normal
#print axioms TotalJets.normal_step
#print axioms TotalJets.normal_sum
#print axioms TotalJets.normal_vanish
#print axioms TotalJets.each
#print axioms TotalJets.each_apply
#print axioms TotalJets.each_single
#print axioms TotalJets.each_charge
#print axioms TotalJets.charge_div
#print axioms TotalJets.charge_rel
#print axioms TotalJets.charge_gen
#print axioms TotalJets.reduced
#print axioms TotalJets.boundary
#print axioms TotalJets.commute_sum
#print axioms TotalJets.contract_first
#print axioms TotalJets.contract_second
#print axioms TotalJets.homotopy
#print axioms TotalJets.reduced_gen
#print axioms TotalJets.boundary_gen
#print axioms TotalJets.Euler_gen
#print axioms TotalJets.Euler_rel
#print axioms TotalJets.normal_charge
#print axioms TotalJets.normal_rel_step
#print axioms TotalJets.normal_rel
#print axioms TotalJets.normal_cancel
#print axioms TotalJets.normal_nil
#print axioms TotalJets.nilpotent

end TotalJets
end
