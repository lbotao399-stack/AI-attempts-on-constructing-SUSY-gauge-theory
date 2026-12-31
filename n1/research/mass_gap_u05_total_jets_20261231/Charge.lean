import TotalJets.Variation
import TotalJets.Derivatives

/-! # A commuting charge on the classical quotient -/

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
open LatticeDag
open LatticeGap.Smooth
variable {ds : List (Fin 4)} {a : Fin 3} {α : Fin 4} {m k : ℕ}
variable {Φ : Smooth} {x y : R4} {w v : R4 → Fin 3 → ℂ}
variable {V W : Label}

/-! Lowering and gluino number operators on classical labels in Euclidean axes. -/

theorem low_zero (h : V ∈ Label.dim n) (e : n < 3) : V = 0 := by
  obtain ⟨P,hP,hV⟩ := h
  apply Subtype.ext
  change V.1 = 0
  change classicalZero.mkQ P = V.1 at hV
  rwa [raw_small hP.1 e, map_zero, eq_comm] at hV

def lowerQ (μ : Fin 4) : Module.End ℂ Classical :=
  classicalZero.mapQ classicalZero (lower μ) (fun _ h => lower_zero μ h)

def K (μ : Fin 4) : Module.End ℂ Label :=
  (lowerQ (μ-1)).restrict (fun z hz => by
    obtain ⟨n,P,hP,hV⟩ := label_rep ⟨z,hz⟩
    have e : z = classicalZero.mkQ P := congrArg Subtype.val hV
    rw [e]
    exact (labelAt _ (lower_poly (μ-1) hP)).property)

theorem K_rep (μ : Fin 4) (e : V.1 = classicalZero.mkQ P) :
    (K μ V).1 = classicalZero.mkQ (lower (μ-1) P) := by
  change lowerQ (μ-1) V.1 = _
  rw [e]
  rfl

theorem K_level (μ : Fin 4) (h : V ∈ Label.dim n) :
    K μ V ∈ Label.dim (n-2) := by
  obtain ⟨P,hP,hV⟩ := h
  exact ⟨_,lower_poly _ hP,(K_rep μ (V := V) hV.symm).symm⟩

def charge : Module.End ℂ Label := (K 0 ∘ₗ D 0) - (D 0 ∘ₗ K 0)

theorem D_rep (μ : Fin 4) (h : P ∈ polyDim n) (e : V.1 = classicalZero.mkQ P) :
    (D μ V).1 = classicalZero.mkQ (total (μ-1) P) :=
  deriv_rep _ h e

theorem charge_rep (h : P ∈ polyDim n) (e : V.1 = classicalZero.mkQ P) :
    (charge V).1 = classicalZero.mkQ (number P) := by
  change (K 0 (D 0 V)).1 - (D 0 (K 0 V)).1 = _
  rw [K_rep _ (D_rep _ h e),D_rep _ (lower_poly _ h) (K_rep _ e),
    lower_total, if_pos rfl, map_add, add_sub_cancel_left]

theorem charge_level (h : V ∈ Label.dim n) : charge V ∈ Label.dim n := by
  obtain ⟨P,hP,hV⟩ := h
  exact ⟨_,number_poly hP,(charge_rep (V := V) hP hV.symm).symm⟩

/-! The only commutator needed for the Koszul calculation. -/

theorem K_D (μ ν : Fin 4) (V : Label) :
    K μ (D ν V) = D ν (K μ V) + if ν = μ then charge V else 0 := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  apply Subtype.ext
  rw [K_rep _ (D_rep _ h rfl),lower_total]
  by_cases e : ν = μ
  · subst ν
    rw [if_pos rfl,if_pos rfl,map_add,Submodule.coe_add,
      D_rep _ (lower_poly _ h) (K_rep _ rfl), charge_rep h rfl]
  have a : ν - 1 ≠ μ - 1 := fun u => e (sub_left_inj.mp u)
  rw [if_neg a,if_neg e,add_zero,add_zero,D_rep _ (lower_poly _ h) (K_rep _ rfl)]

theorem charge_D (μ : Fin 4) (V : Label) : charge (D μ V) = D μ (charge V) := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  apply Subtype.ext
  rw [charge_rep (total_poly _ h) (D_rep _ h rfl),number_total,
    D_rep _ (number_poly h) (charge_rep h rfl)]

theorem charge_K (μ : Fin 4) (V : Label) : charge (K μ V) = K μ (charge V) := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  apply Subtype.ext
  rw [charge_rep (lower_poly _ h) (K_rep _ rfl),number_lower,
    K_rep _ (charge_rep h rfl)]

theorem D_comm (μ ν : Fin 4) (V : Label) : D μ (D ν V) = D ν (D μ V) :=
  deriv_comm _ _ _

#print axioms TotalJets.low_zero
#print axioms TotalJets.lowerQ
#print axioms TotalJets.K
#print axioms TotalJets.K_rep
#print axioms TotalJets.K_level
#print axioms TotalJets.charge
#print axioms TotalJets.D_rep
#print axioms TotalJets.charge_rep
#print axioms TotalJets.charge_level
#print axioms TotalJets.K_D
#print axioms TotalJets.charge_D
#print axioms TotalJets.charge_K
#print axioms TotalJets.D_comm

end TotalJets
end
