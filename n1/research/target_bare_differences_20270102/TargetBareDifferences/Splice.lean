import TargetBareDifferences.Deep
import TargetBareDifferences.Central

/-! The coding has a full right inverse and eventually fixes every preset physical column after mixing. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open Filter

def embed (k : ℕ) : End := plug (wires_fetch k)
def readBack (k : ℕ) : End := plug (wires_deposit k)
def shallow (k : ℕ) : End := plug (wires_clear k)

def prepare (k : ℕ) : End :=
  (writePath []).comp (shallow k) + (readBack k).comp (LinearMap.id - shallow k)

theorem prepared (k : ℕ) (v : Bare) :
    prepare k v = writePath [] (shallow k v) + readBack k (v - shallow k v) := rfl

theorem embedded (k : ℕ) (v : Bare) : readBack k (embed k v) = v := by
  apply Subtype.ext
  funext U
  rw [readBack, embed, plug_read, plug_read, fetch_deposit]

theorem frozen (k : ℕ) (v : Bare) (U : Links) :
    (shallow k (embed k v)).val U = v.val (fun _ => 1) := by
  rw [shallow, embed, plug_read, plug_read, fetch_clear]

theorem retract (k : ℕ) (v : Bare) : prepare k (embed k v) = v := by
  have h : writePath [] (shallow k (embed k v)) = readBack k (shallow k (embed k v)) := by
    apply Subtype.ext
    funext U
    rw [written, ink, one_smul, readBack, plug_read, frozen, frozen]
  rw [prepared, h, map_sub, embedded, add_sub_cancel]

theorem eventually_clear (v : Bare) :
    ∀ᶠ k in atTop, ∀ U, v.val (clear k U) = v.val U := by
  refine Algebra.adjoin_induction
    (p := fun f _ => ∀ᶠ k in atTop, ∀ U, f (clear k U) = f U) ?_ ?_ ?_ ?_ v.property
  · rintro _ (⟨⟨e,a,b⟩,rfl⟩ | ⟨q,rfl⟩)
    · filter_upwards [escape e] with k hk U
      exact congrArg (fun g : SU2 => algebraMap ℂ Gluinos (g.val a b))
        (show clear k U e = U e from if_neg hk)
    · exact Eventually.of_forall fun _ _ => rfl
  · exact fun _ => Eventually.of_forall fun _ _ => rfl
  · intro f g _ _ hf hg
    filter_upwards [hf,hg] with k a b U
    rw [Pi.add_apply, Pi.add_apply, a, b]
  · intro f g _ _ hf hg
    filter_upwards [hf,hg] with k a b U
    rw [Pi.mul_apply, Pi.mul_apply, a, b]

theorem preset (v : Bare) : ∀ᶠ k in atTop, prepare k v = writePath [] v := by
  filter_upwards [eventually_clear v] with k h
  have e : shallow k v = v := by
    apply Subtype.ext; funext U
    rw [shallow, plug_read, h]
  rw [prepared, e, sub_self, map_zero, add_zero]

end
end TargetBareDifferences

#print axioms TargetBareDifferences.embed
#print axioms TargetBareDifferences.readBack
#print axioms TargetBareDifferences.shallow
#print axioms TargetBareDifferences.prepare
#print axioms TargetBareDifferences.prepared
#print axioms TargetBareDifferences.embedded
#print axioms TargetBareDifferences.frozen
#print axioms TargetBareDifferences.retract
#print axioms TargetBareDifferences.eventually_clear
#print axioms TargetBareDifferences.preset
