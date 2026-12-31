import LatticeSymm.Action
import LatticeSymm.Pair

/-! The S and T colour contractions of Antiperiodic Ward §1. All spin
components are still present. The half in S is for the ordered plane sum. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm

abbrev Column := Fin 4 → Label

def currentT (ν i : Fin 4) : Label :=
  ∑ b, act (gammaSpin b) (pair ν b) i

def plane (ν a b : Fin 4) : Column :=
  act (gammaSpin a) (act (gammaSpin b) (act (gammaSpin ν) (pair a b)))

def currentS (ν i : Fin 4) : Label :=
  (1 / 2 : ℂ) • ∑ a, ∑ b, plane ν a b i

theorem act_dim {v : Column} (h : ∀ i, v i ∈ Label.dim 7)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : act A v i ∈ Label.dim 7 :=
  sum_mem fun j _ => Submodule.smul_mem _ _ (h j)

theorem currentT_dim (ν i : Fin 4) : currentT ν i ∈ Label.dim 7 :=
  sum_mem fun b _ => act_dim (pair_dim ν b) _ _

theorem currentS_dim (ν i : Fin 4) : currentS ν i ∈ Label.dim 7 :=
  Submodule.smul_mem _ _ (sum_mem fun a _ => sum_mem fun b _ =>
    act_dim (act_dim (act_dim (pair_dim a b) (gammaSpin ν)) (gammaSpin b)) (gammaSpin a) i)

/-- One spin column with the sign from the uncontracted vector indices. -/
def Transforms (ρ σ : Fin 4) (w : ℂ) (v v' : Column) : Prop :=
  ∀ i, lquarter ρ σ (v i) = w • act (spinT ρ σ) v' i

variable {ρ σ : Fin 4} {w : ℂ} {v v' : Column}

theorem Transforms.gamma (t : Transforms ρ σ w v v') (h : ρ ≠ σ) (ν : Fin 4) :
    Transforms ρ σ (w * dirSign σ ν) (act (gammaSpin ν) v)
      (act (gammaSpin (Equiv.swap ρ σ ν)) v') := by
  intro i
  rw [act_map]
  simp only [t _, act_weights, act_gamma h, smul_smul]

theorem Transforms.scale (t : Transforms ρ σ w v v') (z : ℂ) :
    Transforms ρ σ w (fun i => z • v i) (fun i => z • v' i) := by
  intro i
  rw [map_smul, t, act_weights, smul_comm]

theorem contracted {x y : Fin 4 → Column}
    (t : ∀ b, Transforms ρ σ w (x b) (y (Equiv.swap ρ σ b))) :
    Transforms ρ σ w (fun i => ∑ b, x b i) (fun i => ∑ b, y b i) := by
  intro i
  rw [map_sum, act_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.swap ρ σ)
    (fun b => w • act (spinT ρ σ) (y b) i)]
  exact Finset.sum_congr rfl fun b _ => t b i

theorem pair_transforms (ρ σ a b : Fin 4) :
    Transforms ρ σ ((dirSign σ a : ℂ) * dirSign σ b) (pair a b)
      (pair (Equiv.swap ρ σ a) (Equiv.swap ρ σ b)) := pair_turn ρ σ a b

theorem T_transforms (h : ρ ≠ σ) (ν : Fin 4) :
    Transforms ρ σ (dirSign σ ν) (currentT ν) (currentT (Equiv.swap ρ σ ν)) := by
  refine contracted (x := fun b => act (gammaSpin b) (pair ν b))
    (y := fun b => act (gammaSpin b) (pair (Equiv.swap ρ σ ν) b)) fun b => ?_
  have e := (pair_transforms ρ σ ν b).gamma h b
  rwa [mul_assoc, ← Complex.ofReal_mul, dirSign_sq, Complex.ofReal_one, mul_one] at e

theorem plane_transforms (h : ρ ≠ σ) (ν a b : Fin 4) :
    Transforms ρ σ (dirSign σ ν) (plane ν a b)
      (plane (Equiv.swap ρ σ ν) (Equiv.swap ρ σ a) (Equiv.swap ρ σ b)) := by
  have t := (((pair_transforms ρ σ a b).gamma h ν).gamma h b).gamma h a
  have e : (dirSign σ a : ℂ) * dirSign σ b * dirSign σ ν * dirSign σ b * dirSign σ a =
      (dirSign σ ν : ℂ) := by
    have f (j) : (dirSign σ j : ℂ) * dirSign σ j = 1 := by
      rw [← Complex.ofReal_mul, dirSign_sq, Complex.ofReal_one]
    calc
      _ = ((dirSign σ a : ℂ) * dirSign σ a) * ((dirSign σ b : ℂ) * dirSign σ b) * dirSign σ ν := by ring
      _ = _ := by rw [f, f, one_mul, one_mul]
  rw [e] at t
  exact t

theorem S_transforms (h : ρ ≠ σ) (ν : Fin 4) :
    Transforms ρ σ (dirSign σ ν) (currentS ν) (currentS (Equiv.swap ρ σ ν)) := by
  have s (a) := contracted (x := plane ν a)
    (y := plane (Equiv.swap ρ σ ν) (Equiv.swap ρ σ a)) (plane_transforms h ν a)
  exact (contracted (x := fun a i => ∑ b, plane ν a b i)
    (y := fun a i => ∑ b, plane (Equiv.swap ρ σ ν) a b i) s).scale _

end LatticeSymm

#print axioms LatticeSymm.act_dim
#print axioms LatticeSymm.currentT_dim
#print axioms LatticeSymm.currentS_dim
#print axioms LatticeSymm.Transforms.gamma
#print axioms LatticeSymm.Transforms.scale
#print axioms LatticeSymm.contracted
#print axioms LatticeSymm.pair_transforms
#print axioms LatticeSymm.T_transforms
#print axioms LatticeSymm.plane_transforms
#print axioms LatticeSymm.S_transforms
