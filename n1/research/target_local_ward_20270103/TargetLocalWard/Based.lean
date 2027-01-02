import TargetLocalWard.Patch

/-! A based gauge action suffices for shift invariance in one colour. The action at the base is exactly the identity. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*} {P : Set (Edge N)} {f : GaugeField N → Y}
def BasedLaw (ρ : Chart N) (P : Set (Edge N)) (o : Lattice N) (f : GaugeField N → Y) : Prop :=
  ∀ᶠ z : Frame N × Frame N in 𝓝 0, ∀ g : Lattice N → SU2, g o = 1 →
    (∀ e ∈ P, gaugeTransform g (ρ.field z.1) e = ρ.field z.2 e) →
      readField ρ f z.2 = readField ρ f z.1

theorem based {o : Lattice N} (h : PatchLaw ρ P f) : BasedLaw ρ P o f :=
  h.mono fun _ hx g _ => hx g

def Matched (P : Set (Edge N)) (v : Line N) : Prop :=
  ∃ p : Lattice N → ℝ, ∀ e ∈ P, v e = gradient p e

def sweep (a : Fin 3) (u v : Line N) : (ℝ × ℝ) →L[ℝ] Frame N :=
  (axis a).comp (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v)

theorem sweep_eval (a : Fin 3) (u v : Line N) (t s : ℝ) :
    sweep a u v (t,s) = axis a (t • u + s • v) := rfl

theorem sliding {o : Lattice N} (h : BasedLaw ρ P o f) (a : Fin 3) (u : Line N)
    {v : Line N} (hv : Matched P v) :
    (readField ρ f ∘ sweep a u v) =ᶠ[𝓝 0] (readField ρ f ∘ sweep a u 0) := by
  obtain ⟨p,hp⟩ := hv
  have ht : Tendsto (fun z => (sweep a u 0 z, sweep a u v z)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0,0) : Frame N × Frame N))
    simpa using ((sweep a u 0).continuous.prodMk (sweep a u v).continuous).tendsto 0
  filter_upwards [ht.eventually h] with z hz
  obtain ⟨t,s⟩ := z
  refine hz (fun x => arc a (s * (p x - p o))) (by simp [arc_zero]) ?_
  intro e he
  rw [sweep_eval,sweep_eval,gauge_axis,ρ.on_axis]
  congr 1
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,hp e he,gradient]
  ring

end
end TargetLocalWard

#print axioms TargetLocalWard.BasedLaw
#print axioms TargetLocalWard.based
#print axioms TargetLocalWard.Matched
#print axioms TargetLocalWard.sweep
#print axioms TargetLocalWard.sweep_eval
#print axioms TargetLocalWard.sliding
