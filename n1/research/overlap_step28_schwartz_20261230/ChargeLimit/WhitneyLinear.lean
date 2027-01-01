import ChargeLimit.WhitneyUpper
import ChargeLimit.WhitneyLower

/-! Linear maps for the curl and the actual two-link restriction.
The vertical subspace is a space of curvatures, so gauge kernels are harmless. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def exterior (N : ℕ+) : Edges N →ₗ[ℝ] Faces N where
  toFun := curl
  map_add' := by
    intro A B
    funext i j x
    simp only [delta,Pi.add_apply]
    ring
  map_smul' := by
    intro r A
    funext i j x
    simp only [delta,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def restriction (N : ℕ+) : Edges (N*2) →ₗ[ℝ] Edges N where
  toFun := down
  map_add' := by
    intro A B
    funext i x
    simp only [down_formula,Pi.add_apply]
    ring
  map_smul' := by
    intro r A
    funext i x
    simp only [down_formula,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def prolong (N : ℕ+) : Edges N →ₗ[ℝ] Edges (N*2) where
  toFun := up
  map_add' := by
    intro A B
    funext i y
    obtain ⟨⟨x,b⟩,rfl⟩ := (cells N).surjective y
    simp only [cells_apply,up_node,Pi.add_apply,blend,Finset.sum_add_distrib,add_div]
  map_smul' := by
    intro r A
    funext i y
    obtain ⟨⟨x,b⟩,rfl⟩ := (cells N).surjective y
    simp only [cells_apply,up_node,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      blend,← Finset.mul_sum,mul_div_assoc]

def vertical (N : ℕ+) := (LinearMap.ker (restriction N)).map (exterior (N*2))

lemma vertical_iff {Z : Faces (N*2)} : Z ∈ vertical N ↔
    ∃ a : Edges (N*2), down a = 0 ∧ curl a = Z := Iff.rfl

lemma down_sub (a b : Edges (N*2)) : down (a-b) = down a - down b :=
  map_sub (restriction N) a b

end ChargeLimit.Whitney
