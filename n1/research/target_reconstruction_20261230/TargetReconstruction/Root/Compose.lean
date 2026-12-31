import TargetReconstruction.Root.Nodes

namespace TargetReconstruction
open MeasureTheory Filter Paper
open scoped SchwartzMap

attribute [local instance] Inputs.group Inputs.module

namespace Compose

variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [MeasurableSpace S]
  {P : Measure S} {F : S → Theory V} {T : Theory V} {o : Ops V} {hT : Wightman o T}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def Good (U : QuantumTheory) : Prop :=
  IsWightman U ∧ Interacting U ∧ Nonempty (Supersymmetry U)

def Matches (T : Theory V) (j : (Field → ℂ) →ₗ[ℂ] V) (U : QuantumTheory) : Prop :=
  ∀ {k : ℕ} (l : Fin k → Field) x, U.continued l x = T.continued (fun i => j (unit (l i))) x

/-- Choose a target in each sector, keeping the original continuation even on the exceptional set. -/
theorem chooseFamily (h : ∀ᵐ s ∂P, ∃ U, Good U ∧ Matches (F s) j U) :
    ∃ U : S → QuantumTheory, (∀ᵐ s ∂P, Good (U s)) ∧ ∀ s, Matches (F s) j (U s) := by
  have pick : ∀ s, ∃ U, Matches (F s) j U ∧ ((∃ W, Good W ∧ Matches (F s) j W) → Good U) := by
    intro s
    by_cases hs : ∃ W, Good W ∧ Matches (F s) j W
    · obtain ⟨W, hw, hm⟩ := hs
      exact ⟨W, hm, fun _ => hw⟩
    · exact ⟨(F s).seen j, fun _ _ => rfl, fun hex => (hs hex).elim⟩
  choose U hm hg using pick
  exact ⟨U, h.mono hg, hm⟩

/-- The product of time factors is constant in the smearing variables. -/
theorem factor {k : ℕ} (f : 𝓢(Fin k → Space, ℂ)) (c : ℂ) (g : (Fin k → Space) → ℂ) :
    (∫ y, f y * c * g y) = c * ∫ y, f y * g y := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change f y * c * g y = c * (f y * g y)
  rw [mul_comm (f y) c, mul_assoc]

/-- The sector average equals the Euclidean correlation on every time-ordered test function. -/
theorem average {G : Points V} (hc : Continues T G) (hd : Decomposes o T hT P F)
    {U : S → QuantumTheory} (hm : ∀ s, Matches (F s) j (U s))
    {k : ℕ} (l : Fin k → Field) (f : 𝓢(Fin k → Space, ℂ)) (hf : TimeOrdered f) :
    Integrable (fun s => (U s).schwinger l f) P ∧
      (∫ s, (U s).schwinger l f ∂P) =
        ∫ y, f y * (∏ i, timeFactor (l i)) * G k y fun i => j (unit (l i)) := by
  let v := fun i => j (unit (l i))
  let c := ∏ i, timeFactor (l i)
  obtain ⟨hi, hav⟩ := hd.smeared v f hf
  have hs : (fun s => (U s).schwinger l f) =
      fun s => c * ∫ y, f y * (F s).continued v (euclidean y) := by
    funext s
    unfold QuantumTheory.schwinger
    rw [factor]
    simp only [hm s l, v, c]
  rw [hs]
  refine ⟨hi.const_mul c, ?_⟩
  rw [integral_const_mul, hav, factor]
  apply congrArg (c * ·)
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : f y = 0
  · simp only [hy, zero_mul]
  · exact congrArg (f y * ·) (hc k v y (hf.2 (subset_closure (show y ∈ Function.support f from hy))))

/-- The field laws, charges and interaction hypotheses supply targets in almost every sector. -/
theorem targets (laws : LawsNode) (target : TargetNode) (X : Inputs) (T : Theory X.V)
    (hT : Wightman X.o T) (hr : Regular T) (hc : Continues T X.G)
    (hn : ∀ v, IsNull X.G v → ∀ f, T.field v f = 0) {F : S → Theory X.V}
    (hd : Decomposes X.o T hT P F) :
    ∀ᵐ s ∂P, ∃ U, Good U ∧ Matches (F s) X.j U := by
  have hl := laws X.V X.o X.o' X.G X.j X.d X.δ X.δstar X.z X.y X.w T hT
    X.countable X.euclidean hc hn X.labels X.laws S P F hd
  filter_upwards [hl, X.charges T hT hr hc hn S P F hd, X.interaction T hT hr hc hn S P F hd]
    with s hfield hcharge hint
  obtain ⟨Q, Qstar, hQ⟩ := hcharge
  obtain ⟨U, hw, hi, hs, hm⟩ := target X.V X.o X.o' X.j X.δ X.δstar X.z X.y X.w (F s) Q Qstar
    X.laws.w_ne (hd.wightman s) (hd.unique s) X.labels hfield hQ hint.1 hint.2
  exact ⟨U, ⟨hw, hi, hs⟩, hm⟩

end Compose

/-- Reconstruction and sector decomposition identify the single lattice limit with the target average. -/
theorem rootNode : RootNode := by
  rintro lim laws target reconstruct sectors ⟨X⟩
  obtain ⟨T, hT, hr, hc, hn⟩ := reconstruct X.V X.o X.G X.euclidean
  obtain ⟨S, mS, P, F, hd⟩ := sectors X.V X.o T hT hr X.countable
  obtain ⟨U, hu, hm⟩ := Compose.chooseFamily (Compose.targets laws target X T hT hr hc hn hd)
  obtain ⟨N, a, β, Z, hpos, ha, hperiod, hβ, hz, hlim⟩ :=
    lim X.V X.G X.j X.c X.N X.a X.β X.Z X.limit
  refine ⟨X.c, N, a, β, Z, S, mS, P, U, X.limit.cutoff, hpos, ha, hperiod, hβ, hz, hd.prob, hu, ?_⟩
  intro k l f hf
  obtain ⟨hi, hav⟩ := Compose.average hc hd hm l f hf
  refine ⟨hi, ?_⟩
  rw [hav]
  exact hlim k l f hf

end TargetReconstruction
