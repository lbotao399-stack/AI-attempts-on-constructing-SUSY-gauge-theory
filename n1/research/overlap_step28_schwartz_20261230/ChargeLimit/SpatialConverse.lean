import ChargeLimit.SpatialDual
import ChargeLimit.RowContinuation

/-! Recover the spatial chart comparisons from invariance of the
vacuum row in the presence of the ordered envelope. -/
noncomputable section
open Paper
open scoped SchwartzMap
namespace ChargeLimit.Rotation
open Physical Physical.Frames Ordered Tubes Reconstruction
variable {k : ℕ} {A : Spin} {D : Data}

lemma SpatialSpin.cone (h : SpatialSpin A) {ξ : Bundle k} (hx : ξ ∈ jointCone k) :
    onBundle k A ξ ∈ jointCone k := by
  intro n
  have he : tailSum k n (onBundle k A ξ) = L A (tailSum k n ξ) := by
    rw [tailSum_apply,tailSum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rfl
    · exact (map_zero _).symm
  rw [he]
  exact ⟨fun hn => by rw [(hx n).1 hn,map_zero],by rw [h.time]; exact (hx n).2.1,
    by rw [quadratic]; exact (hx n).2.2⟩

lemma SpatialSpin.exponent_eq (h : SpatialSpin A) (z : ComplexPoints k) (ξ : Bundle k) :
    exponent k (spatial A z) ξ = exponent k z (onBundle k A⁻¹ ξ) := by
  rw [exponent_apply,exponent_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [spatial,onBundle_apply,L_apply,Matrix.mulVec,dotProduct,h.transpose,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma SpatialSpin.fits (h : SpatialSpin A) {z : ComplexPoints k} {φ : 𝓢(Bundle k,ℂ)}
    (hp : FitsPhase z φ) : FitsPhase (spatial A z) (Rotation.dual k A φ) := by
  intro ξ hξ
  have he := (onBundle k A⁻¹).continuous.continuousAt.eventually (hp _ (h.inv.cone hξ))
  filter_upwards [he] with y hy
  rw [h.exponent_eq,dual_apply]
  exact hy

theorem recover_isotropic (hd : Envelope D) (hr : RowChecks D.moment) : Isotropic D := by
  intro A ha k l x hx
  have he := (chamber_iff x).mp hx
  rw [point_eq hd.regular _ hx,continue_row hd (hr.lorentz A) (dual k A)
    ha.dual_packet he (ha.tube he) (fun _ h => ha.fits h),ha.slice]
  have hp := (chamber_iff _).mpr (ha.slice x ▸ ha.tube he)
  simp only [point_eq hd.regular _ hp]

end ChargeLimit.Rotation
