import ChargeLimit.WhitneyDown
import ChargeLimit.WhitneyEnergy
import ChargeLimit.ForceTiles

/-! A lower bound for every fine realization. The coefficient four
uses disjointness of the four tiles for one ordered plane. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

lemma tiles (a : Edges (N*2)) (i j : Fin 4) (x : Sites N) :
    curl (down a) i j x =
    ∑ p : Force.Corner, curl a i j (Force.foot x i j p) := by
  rw [four]
  simp only [tile,Force.Corner,Fintype.sum_prod_type,Fintype.sum_bool,Force.foot,Force.offset,
    Bool.false_eq_true,↓reduceIte,add_zero]
  ring

lemma subgrid (h : i ≠ j) (f : Scalar (N*2)) :
    ∑ x : Sites N, ∑ p : Force.Corner, f (Force.foot x i j p)^2 ≤ mass f := by
  let g (u : Sites N × Force.Corner) := Force.foot u.1 i j u.2
  have hi : Function.Injective g := by
    rintro ⟨x,p⟩ ⟨y,q⟩ he
    obtain ⟨rfl,rfl⟩ := Force.separate_foot h (show Force.foot x i j p = Force.foot y i j q from he)
    rfl
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun y => f y ^ 2)
    (Finset.subset_univ (Finset.univ.image g)) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image hi.injOn,Fintype.sum_prod_type] at he
  exact he

lemma plane_lower (a : Edges (N*2)) (i j : Fin 4) :
    mass (curl (down a) i j) ≤ 4 * mass (curl a i j) := by
  by_cases h : i = j
  · subst j
    simp [diag,mass]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (subgrid h (curl a i j)) (by norm_num))
  rw [mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [tiles]
  have hs : (∑ p : Force.Corner, curl a i j (Force.foot x i j p))^2 ≤
      ((Finset.univ : Finset Force.Corner).card:ℝ) *
        ∑ p : Force.Corner, curl a i j (Force.foot x i j p)^2 :=
    sq_sum_le_card_mul_sum_sq
  rwa [show (Finset.univ : Finset Force.Corner).card = 4 from by decide,Nat.cast_ofNat] at hs

theorem lower (a : Edges (N*2)) : energy (down a) ≤ 4 * energy a := by
  simp only [energy,action,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => plane_lower a i j

end ChargeLimit.Whitney
