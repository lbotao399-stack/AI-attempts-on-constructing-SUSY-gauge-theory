import Step08ActualReflectionPfaffian
import Step08SiteSelectorKernel
namespace Paper
open Matrix Complex
noncomputable section
namespace SiteSelector
variable {N : ℕ+}

abbrev insert (x : Lattice N) (a : Fin 3) : Matrix (Fin 4) (Component N) ℂ :=
  SiteSelectorKernel.insert x a

/-- The selector on one site and colour picks an actual matrix row. -/
theorem row_apply {ι : Type*} (x : Lattice N) (a : Fin 3)
    (M : Matrix (Component N) ι ℂ) (α : Fin 4) (p : ι) :
    (insert x a*M : Matrix (Fin 4) ι ℂ) α p=M (x,α,a) p :=
  SiteSelectorKernel.row_apply x a M α p

/-- Literal actual spin field operation intertwines one fixed site-column. -/
theorem onSpin_right (x : Lattice N) (a : Fin 3) (S : Matrix (Fin 4) (Fin 4) ℂ) :
    (insert x a * onSpin (N:=N) S : Matrix (Fin 4) (Component N) ℂ) = S * insert x a :=
  SiteSelectorKernel.insert_spin_right x a S

theorem perm_right (cut : Lattice N) (μ : Fin 4) (x : Lattice N) (a : Fin 3) :
    insert x a*reflectPermutationMatrix cut μ=insert (reflectSite cut μ x) a := by
  unfold reflectPermutationMatrix
  rw [PEquiv.mul_toMatrix_toPEquiv]
  ext α q
  change (if reflectComponent cut μ q=(x,α,a) then (1:ℂ) else 0)=
    if q=(reflectSite cut μ x,α,a) then 1 else 0
  have h : reflectComponent cut μ q=(x,α,a) ↔ q=(reflectSite cut μ x,α,a) := by
    change reflectComponent cut μ q=(x,α,a) ↔ q=reflectComponent cut μ (x,α,a)
    constructor
    · intro h
      rw [← h,reflectComponent_involutive cut μ q]
    · intro h
      rw [h,reflectComponent_involutive cut μ (x,α,a)]
  by_cases hh : q=(reflectSite cut μ x,α,a)
  · rw [if_pos hh,if_pos (h.mpr hh)]
  · rw [if_neg hh,if_neg (fun z => hh (h.mp z))]

theorem frame_right (cut : Lattice N) (μ : Fin 4) (x : Lattice N) (a : Fin 3) :
    insert x a*reflectionSourceFrame cut μ=
      reflectionSpin μ*insert (reflectSite cut μ x) a := by
  unfold reflectionSourceFrame
  calc
    _ = (insert x a*reflectPermutationMatrix cut μ)*onSpin (reflectionSpin μ) :=
      (Matrix.mul_assoc _ _ _).symm
    _ = insert (reflectSite cut μ x) a*onSpin (reflectionSpin μ) :=
      congrArg (fun A : Matrix (Fin 4) (Component N) ℂ => A*onSpin (reflectionSpin μ)) (perm_right cut μ x a)
    _ = _ := onSpin_right (reflectSite cut μ x) a (reflectionSpin μ)

#print axioms row_apply
#print axioms onSpin_right
#print axioms frame_right
end SiteSelector
end
end Paper
