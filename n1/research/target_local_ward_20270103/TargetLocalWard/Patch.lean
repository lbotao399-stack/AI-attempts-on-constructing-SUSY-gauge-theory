import TargetLocalWard.Coordinates

/-! Local gauge invariance on a patch, without a choice of cut or extension of the function outside the gauge group. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*}

def readField (ρ : Chart N) (f : GaugeField N → Y) (x : Frame N) : Y := f (ρ.field x)

def PatchLaw (ρ : Chart N) (P : Set (Edge N)) (f : GaugeField N → Y) : Prop :=
  ∀ᶠ z : Frame N × Frame N in 𝓝 0, ∀ g : Lattice N → SU2,
    (∀ e ∈ P, gaugeTransform g (ρ.field z.1) e = ρ.field z.2 e) →
      readField ρ f z.2 = readField ρ f z.1

theorem of_invariant {P : Set (Edge N)} {f : GaugeField N → Y}
    (inv : ∀ g U, f (gaugeTransform g U) = f U)
    (dep : ∀ U V, (∀ e ∈ P, U e = V e) → f U = f V) : PatchLaw ρ P f :=
  Filter.Eventually.of_forall fun _ g h => (dep _ _ h).symm.trans (inv g _)

theorem half_turn {P : Set (Edge N)} {f : GaugeField N → Y}
    (h : PatchLaw ρ P f) (a : Fin 3) :
    (readField ρ f ∘ turn a) =ᶠ[𝓝 (0 : Frame N)] readField ρ f := by
  have ht : Tendsto (fun x : Frame N => (x, turn a x)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0,0) : Frame N × Frame N))
    simpa using (continuous_id.prodMk (turn (N:=N) a).continuous).tendsto (0 : Frame N)
  filter_upwards [ht.eventually h] with x hx
  exact hx (fun _ => pole a) fun e _ => congrFun (ρ.on_turn a x) e

def gradient (p : Lattice N → ℝ) (e : Edge N) : ℝ :=
  p e.1 - p (e.1 + unitStep e.2)

theorem gauge_axis (a : Fin 3) (p : Lattice N → ℝ) (u : Line N) (e : Edge N) :
    gaugeTransform (fun v => arc a (p v)) (ρ.field (axis a u)) e =
      arc a (u e + gradient p e) := by
  simp only [gaugeTransform,ρ.on_axis,inverse_arc,← arc_add,gradient]
  congr 1
  ring

end
end TargetLocalWard

#print axioms TargetLocalWard.readField
#print axioms TargetLocalWard.PatchLaw
#print axioms TargetLocalWard.of_invariant
#print axioms TargetLocalWard.half_turn
#print axioms TargetLocalWard.gradient
#print axioms TargetLocalWard.gauge_axis
