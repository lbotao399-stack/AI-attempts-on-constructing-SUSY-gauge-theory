import ColorModes
import FlattenBox

/-!
# The three adjoint colors form an orthogonal basis at every site
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

open Module Finset
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance Op)
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
variable {n : ℕ}

theorem tint_sq (a : Fin 3 → ℂ) (ha : (∑ j, star (a j)*a j) = 1) (u : Spin) :
    ‖tint a u‖^2 = ‖u‖^2 := by
  apply Complex.ofReal_injective
  rw [←inner_square,←inner_square,tint_inner,ha,one_mul]

theorem triple_sq (u v w : Spin) :
    ‖tint upper u + tint lowerColor v + tint neutral w‖^2 = ‖u‖^2 + ‖v‖^2 + ‖w‖^2 := by
  have a : ⟪tint upper u,tint lowerColor v⟫_ℂ=0 := by
    rw [tint_inner,upper,lowerColor,color_isometry]
    simp
  have b : ⟪tint upper u + tint lowerColor v,tint neutral w⟫_ℂ=0 := by
    rw [inner_add_left,tint_inner,tint_inner,upper,lowerColor,neutral_inner,neutral_inner]
    simp
  have c := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ b
  have d := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ a
  simp only [←sq] at c d
  rw [c,d,
      tint_sq upper (by rw [upper,color_isometry]; simp),
      tint_sq lowerColor (by rw [lowerColor,color_isometry]; simp),
      tint_sq neutral neutral_unit]

def paint (p : Site n ≃ α) (a : Fin 3 → ℂ) : Section α →ₗ[ℂ] Fields n where
  toFun v := asSite.symm fun x => tint a (v (p x))
  map_add' u v := by
    apply PiLp.ext
    intro x
    exact map_add (tint a) (u (p x)) (v (p x))
  map_smul' c v := by
    apply PiLp.ext
    intro x
    exact map_smul (tint a) c (v (p x))

theorem paint_at (p : Site n ≃ α) (a : Fin 3 → ℂ) (v : Section α) (x : Site n) :
    paint p a v x = tint a (v (p x)) := rfl

variable (p : Site n ≃ α) (q : Site n ≃ β) (r : Site n ≃ γ)

def palette : (Section α × Section β × Section γ) →ₗ[ℂ] Fields n :=
  (paint p upper).coprod ((paint q lowerColor).coprod (paint r neutral))

theorem palette_apply (u : Section α) (v : Section β) (w : Section γ) :
    palette p q r (u,v,w) = paint p upper u + paint q lowerColor v + paint r neutral w :=
  (add_assoc _ _ _).symm

theorem section_sq (v : Section α) : ‖v‖^2 = ∑ x, ‖v x‖^2 := by rw [PiLp.norm_sq_eq_of_L2]

theorem palette_norm (u : Section α) (v : Section β) (w : Section γ) :
    ‖palette p q r (u,v,w)‖^2 = ‖u‖^2 + ‖v‖^2 + ‖w‖^2 := by
  rw [palette_apply,PiLp.norm_sq_eq_of_L2,section_sq u,section_sq v,section_sq w]
  simp only [PiLp.add_apply,paint_at,triple_sq,sum_add_distrib,
    Equiv.sum_comp p (fun x => ‖u x‖^2), Equiv.sum_comp q (fun x => ‖v x‖^2),
    Equiv.sum_comp r (fun x => ‖w x‖^2)]

theorem palette_injective : Function.Injective (palette p q r) := by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨u,v,w⟩ e
  have h := palette_norm p q r u v w
  rw [e,norm_zero] at h
  have i : u=0 := norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖v‖,sq_nonneg ‖w‖])
  have j : v=0 := norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖u‖,sq_nonneg ‖w‖])
  have k : w=0 := norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖u‖,sq_nonneg ‖v‖])
  rw [i,j,k]
  rfl

def fieldColors : (Section α × Section β × Section γ) ≃ₗ[ℂ] Fields n :=
  LinearEquiv.ofBijective (palette p q r) (by
    have h : finrank ℂ (Section α × Section β × Section γ) = finrank ℂ (Fields n) := by
      simp only [finrank_prod,Section,Fields,Fiber,grid_rank,←Fintype.card_congr p,
        ←Fintype.card_congr q,←Fintype.card_congr r,Spin,Fintype.card_fin]
      ring
    exact ⟨palette_injective p q r,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp (palette_injective p q r)⟩)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.tint_sq
#print axioms XuGap.MagneticGrid.triple_sq
#print axioms XuGap.MagneticGrid.paint_at
#print axioms XuGap.MagneticGrid.palette_apply
#print axioms XuGap.MagneticGrid.section_sq
#print axioms XuGap.MagneticGrid.palette_norm
#print axioms XuGap.MagneticGrid.palette_injective
