import EbTransfer
import EbRange
import FdApprox

/-! Take the graph limit on the bra. The weak time identity moves both the
original bra order and the requested output order onto the ket. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace SchwartzMap
open GoT GoT.Theory FieldReconstruction
namespace InsertionEstimate
variable {T : Theory} {B : MatrixForm T}

theorem bra_limit {V : T.L} {N m : ℕ} {w : T.U.smooth} {u : ℕ → T.U.smooth}
    (a : Bilateral T B V N m) (j : Converges T u w) (f : Test) (k : ℕ) (v : T.U.smooth) :
    Tendsto (fun n => B V f v (T.U.energy k (u n))) atTop
      (𝓝 (B V f v (T.U.energy k w))) := by
  obtain ⟨C,s,_,d⟩ := a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have z := (j (m+k)).const_mul (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f *
    ‖(T.U.energy N v : T.H)‖)
  rw [mul_zero] at z
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) z
  rw [norm_sub_rev,← map_sub,← map_sub,sum_energy T m k]
  exact d f v _

theorem order : OrderClaim := by
  intro T B s q V N m a k
  obtain ⟨C,u,p,b⟩ := transfer s q a (k+m)
  refine ⟨C,u,p,fun f v w => ?_⟩
  obtain ⟨z,h,j⟩ := image_core s m w
  have t := bra_limit a j f k v
  have r := (hilbert j).norm.const_mul (C * u.sup (schwartzSeminormFamily ℂ E4 ℂ) f *
    ‖(T.U.energy (N+m+k) v : T.H)‖)
  refine le_of_tendsto_of_tendsto' t.norm r (fun n => ?_)
  obtain ⟨x,hx⟩ := (show (z n : T.H) ∈ image T m from h n)
  have e : T.U.energy m x = z n := Subtype.ext hx
  have d := b f v x
  rw [sum_energy T k m x,e,show N+(k+m) = N+m+k by omega] at d
  exact d

#print axioms InsertionEstimate.bra_limit
#print axioms InsertionEstimate.order
end InsertionEstimate
