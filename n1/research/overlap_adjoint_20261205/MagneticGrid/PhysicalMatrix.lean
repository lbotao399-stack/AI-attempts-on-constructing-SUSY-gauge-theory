import PhysicalGrid
import XuGap.ActualMagneticGraphClosure
import XuGap.ActualU1AdjointAlgebraU01

/-!
# The full graph matrix acts on the same site Hilbert space

The field components retain their actual ordered indices. Flattening
is an isometry for the counting inner product. All link matrices
act by the physical adjoint representation of SU(2).
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op SU2)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {n : ℕ}

abbrev Fields (n : ℕ) := Grid (Site n) Fiber

def flatten (n : ℕ) : Fields n ≃ₗ[ℂ] (Slot n → ℂ) where
  toFun v := fun i => v i.1 i.2.2 i.2.1
  invFun z := asSite.symm fun x => asSite.symm fun j => asSite.symm fun i => z (x,i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_inner (u v : Fields n) :
    ⟪u,v⟫_ℂ = star (flatten n u) ⬝ᵥ flatten n v := by
  rw [PiLp.inner_apply, dotProduct]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [PiLp.inner_apply,RCLike.inner_apply',Pi.star_apply]
  rfl

def onFields (M : Op n) : Fields n →ₗ[ℂ] Fields n :=
  (flatten n).symm.toLinearMap.comp (M.mulVecLin.comp (flatten n).toLinearMap)

theorem flatten_onFields (M : Op n) (v : Fields n) :
    flatten n (onFields M v) = M *ᵥ flatten n v := rfl

theorem onFields_mul (M L : Op n) (v : Fields n) :
    onFields M (onFields L v) = onFields (M*L) v := by
  apply (flatten n).injective
  simp only [flatten_onFields,mulVec_mulVec]

theorem onFields_star (M : Op n) (u v : Fields n) :
    ⟪onFields M u,v⟫_ℂ = ⟪u,onFields Mᴴ v⟫_ℂ := by
  rw [flatten_inner,flatten_inner,flatten_onFields,flatten_onFields,star_mulVec,dotProduct_mulVec]

theorem onFields_projection (M : Op n) (self : Mᴴ = M) (sq : M*M=M) (x : Fields n) :
    ((LinearMap.range (onFields M)).orthogonalProjection x : Fields n) = onFields M x := by
  apply eq_orthogonalProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _)
  rw [mem_orthogonal]
  rintro _ ⟨v,rfl⟩
  rw [onFields_star,self,map_sub,onFields_mul,sq,sub_self,inner_zero_right]

theorem onFields_graph (w : Slot n → Slot n → ℝ) (hw : ∀ i j, 1 ≤ w i j)
    (hd : ∀ i, w i i=1) (ht : ∀ i j k, w i k ≤ w i j*w j k) (hs : ∀ i j, w i j=w j i)
    (H C : Op n) (hh : H*H=H) (hH : Hᴴ=H) (hc : H*C=0) (ch : C*H=C)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hb' : b<1)
    (hHr : rowBound w H a) (hHc : colBound w H a) (hCr : rowBound w C b) (hCc : colBound w C b) :
    let F := graphF H C
    let d := 2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b)
    (∀ x, ((LinearMap.range (onFields F)).orthogonalProjection x : Fields n) = onFields F x) ∧
    LinearMap.range (onFields F) = LinearMap.range (onFields (H+C)) ∧
    rowBound w (F-H) d ∧ colBound w (F-H) d := by
  obtain ⟨self,sq,fix,r,c⟩ := graph_exact_weighted_closure w hw hd ht hs H C hh hH hc ch
    a b ha hb hb' hHr hHc hCr hCc
  refine ⟨onFields_projection _ self sq, ?_, r, c⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    refine ⟨onFields ((1 + XuGap.ActualMagneticGraphInverse.geomTail (Cᴴ*C)) * (H+C)ᴴ) x, ?_⟩
    rw [onFields_mul,←mul_assoc]
    rfl
  · rintro _ ⟨x,rfl⟩
    exact ⟨onFields (H+C) x, by rw [onFields_mul,fix]⟩

def linkRead (U : SU2) (v : Fiber) : Fiber :=
  asSite.symm fun j => asSite.symm fun i => (adMatrix U *ᵥ (fun l => v l i)) j

theorem linkRead_inner (U : SU2) (u v : Fiber) : ⟪linkRead U u,linkRead U v⟫_ℂ = ⟪u,v⟫_ℂ := by
  have h (p q : Fin 3 → ℂ) :
      star (adMatrix U *ᵥ p) ⬝ᵥ (adMatrix U *ᵥ q) = star p ⬝ᵥ q := by
    have hu : (adMatrix U)ᴴ * adMatrix U = 1 := adjoint_unitaryL U
    rw [star_mulVec, ←dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]
  simp only [PiLp.inner_apply,RCLike.inner_apply']
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h (fun j => u j i) (fun j => v j i)

theorem linkRead_isometric (U : SU2) (v : Fiber) : ‖linkRead U v‖ = ‖v‖ := by
  have h := linkRead_inner U v v
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have e : ‖linkRead U v‖^2 = ‖v‖^2 := by exact_mod_cast h
  nlinarith [norm_nonneg (linkRead U v),norm_nonneg v]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flatten_inner
#print axioms XuGap.MagneticGrid.flatten_onFields
#print axioms XuGap.MagneticGrid.onFields_mul
#print axioms XuGap.MagneticGrid.onFields_star
#print axioms XuGap.MagneticGrid.onFields_projection
#print axioms XuGap.MagneticGrid.onFields_graph
#print axioms XuGap.MagneticGrid.linkRead_inner
#print axioms XuGap.MagneticGrid.linkRead_isometric
