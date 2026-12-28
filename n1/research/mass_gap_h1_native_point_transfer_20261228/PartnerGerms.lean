import D4Bridge.PartnerIdentity
import D4Bridge.AnnularMeasurement

/-! Compare sequences up to exact equality at all sufficiently small radii for each fixed spectator. The threshold does not have to work for all spectators. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {I V T : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] (R : RotationFields V) (D : RotationTests T)
    {L : AnnularPair T V I} {r : ℕ → ℂ} {move : I → I}
def shellNull (I : Type) : Submodule ℂ (ℕ → I → ℂ) where
  carrier := { f | ∀ i, ∀ᶠ n in atTop, f n i = 0 }
  zero_mem' := fun _ => Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro f g a b i
    filter_upwards [a i,b i] with n h k
    simp [h,k]
  smul_mem' := by
    intro c f a i
    filter_upwards [a i] with n h
    simp [h]

theorem germ_eq (f g : ℕ → I → ℂ) :
    (shellNull I).mkQ f = (shellNull I).mkQ g ↔ ∀ i, ∀ᶠ n in atTop, f n i = g n i := by
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change (∀ i, ∀ᶠ n in atTop, (f-g) n i = 0) ↔ _
  simp only [Pi.sub_apply,sub_eq_zero]

def shellGerm (L : AnnularPair T V I) :
    T →ₗ[ℂ] V →ₗ[ℂ] ((ℕ → I → ℂ) ⧸ shellNull I) :=
  LinearMap.mk₂ ℂ (fun h v => (shellNull I).mkQ (L h v))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem germ_read (L : AnnularPair T V I) (h : T) (v : V) :
    shellGerm L h v = (shellNull I).mkQ (L h v) := rfl

def moveGerm (move : I → I) :
    (ℕ → I → ℂ) →ₗ[ℂ] ((ℕ → I → ℂ) ⧸ shellNull I) where
  toFun f := (shellNull I).mkQ (fun n i => f n (move i))
  map_add' f g := ((shellNull I).mkQ.map_add
    (fun n i => f n (move i)) (fun n i => g n (move i)))
  map_smul' c f := (shellNull I).mkQ.map_smul c (fun n i => f n (move i))

theorem germ_flux (L : AnnularPair T V I) :
    R.flux D (shellGerm L) = (shellNull I).mkQ (R.flux D L) := by
  simp only [RotationFields.flux,RotationFields.fluxRow,germ_read,map_sub,map_add]

#print axioms XuGap.NativeSchwartz.shellNull
#print axioms XuGap.NativeSchwartz.germ_eq
#print axioms XuGap.NativeSchwartz.shellGerm
#print axioms XuGap.NativeSchwartz.germ_read
#print axioms XuGap.NativeSchwartz.moveGerm
#print axioms XuGap.NativeSchwartz.germ_flux
end XuGap.NativeSchwartz
