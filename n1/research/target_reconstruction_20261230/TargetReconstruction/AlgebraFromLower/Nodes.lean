import TargetReconstruction.Statements.AlgebraFromLower
import TargetReconstruction.MomentumFromLower.PassA
import TargetReconstruction.MomentumFromLower.Move
import TargetReconstruction.FluxInputs.Bump
import TargetReconstruction.LabelTurns.Laws
import TargetReconstruction.LabelTurns.Reflect
import TargetReconstruction.Current.StarFlows
import TargetReconstruction.PointsFromWords
import TargetReconstruction.PeriodicLimit

/-!
# The algebra for all labels: the nodes of the proof

* `CalcNode`: the laws of the smooth functions, written for smeared words.
* `StarNode`: the adjoint current has the adjoint variation as its flux.
* `FieldNode`, `WordNode`: the flux of a current through a smooth surface around one field, and around a word.
* `DoubleNode`, `CrossNode`: the two nested fluxes in both orders give one label at one field.
* `SideNode`, `PassNode`: the passage to all labels by `Approximated`.
-/

namespace TargetReconstruction.LowerAlgebra
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction TargetReconstruction.Words TargetReconstruction.Lower
open scoped Topology ContDiff ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The weights of `boxFlux`. -/
abbrev wt (μ : Fin 4) : ℂ := Flux.Bump.weight μ

/-- The parity of all labels of a word. -/
def parW (o : Ops V) (w : Word V) : Word V := w.map fun e => (o.par e.1, e.2)

/-- `W` is given by the smooth functions `G`. -/
structure Smooth (W : Word V → ℂ) (G : Points V) : Prop where
  smooth : ∀ k v, ContDiffOn ℝ ∞ (fun y => G k y v) {y | Function.Injective y}
  value : ∀ w, Disjoined w → W w = value G w

/-- The laws of the smooth functions `G`, for the smeared words. -/
structure Calc (o : Ops V) (W : Word V → ℂ) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) : Prop where
  laws : SmearedLaws W
  move : MoveLaw W
  zero : ∀ a, IsNull G a → ∀ (u u' : Word V) (f : Test), Disjoined (u ++ (a,f) :: u') → W (u ++ (a,f) :: u') = 0
  isNull : ∀ a, (∀ (u u' : Word V) (f : Test), Disjoined (u ++ (a,f) :: u') → W (u ++ (a,f) :: u') = 0) → IsNull G a
  derivative : ∀ μ v (u u' : Word V) (f : Test), Disjoined (u ++ (v,f) :: u') → W (u ++ (d μ v,f) :: u') = -W (u ++ (v, der μ f) :: u')
  par : ∀ w, Disjoined w → W (parW o w) = W w
  /-- Two odd fields at the head. -/
  swap : ∀ (a b : V) (g h : Test) (w : Word V), IsNull G (o.par a + a) → IsNull G (o.par b + b) → Disjoined ((a,g) :: (b,h) :: w) → W ((a,g) :: (b,h) :: w) = -W ((b,h) :: (a,g) :: w)

/-- `D` is the variation of the conserved odd current `J`, at points. Parity is asked only up to labels without a field. -/
structure Carrier (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V) : Prop where
  odd : ∀ μ, IsNull G (o.par (J μ) + J μ)
  conserved : IsNull G (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (J μ))
  flux : ∀ k (u : Fin k → V) x, Function.Injective x → ∀ i, Tendsto (fun r => boxFlux G J (x i) r x u) (𝓝[>] 0) (𝓝 (G k x fun n => if n < i then o.par (u n) else if n = i then D (u n) else u n))
  anti : ∀ v, IsNull G (o.par (D v) + D (o.par v))

/-- A real function that is one near the fields of `w` and vanishes near those of `u`. -/
structure Shell (χ : Test) (w u : Word V) : Prop extends Around χ w u where
  real : ∀ x, conj (χ x) = χ x

/-- The flux of `J` through the shell of `χ`, with the sign of `boxFlux`. -/
def shellFlux (W : Word V → ℂ) (J : Fin 4 → V) (χ : Test) (w : Word V) : ℂ := -∑ μ, wt μ * W ((J μ, der μ χ) :: w)

/-- The flux around one field. -/
def FieldFlux (o : Ops V) (W : Word V → ℂ) (J : Fin 4 → V) (D : V →ₗ[ℂ] V) : Prop :=
  ∀ (u u' : Word V) (v : V) (f χ : Test), Disjoined (u ++ (v,f) :: u') → Shell χ [(v,f)] (u ++ u') → shellFlux W J χ (u ++ (v,f) :: u') = W (parW o u ++ (D v,f) :: u')

/-- `D` on one field of the word, the parity on the fields before it. -/
def hits (o : Ops V) (D : V →ₗ[ℂ] V) : Word V → List (Word V)
  | [] => []
  | (v,f) :: w => ((D v,f) :: w) :: (hits o D w).map ((o.par v,f) :: ·)

/-- `A` on one field of the word. -/
def spots (A : V →ₗ[ℂ] V) : Word V → List (Word V)
  | [] => []
  | (v,f) :: w => ((A v,f) :: w) :: (spots A w).map ((v,f) :: ·)

/-- The flux around a word. If the word is empty it is zero. -/
def WordFlux (o : Ops V) (W : Word V → ℂ) (J : Fin 4 → V) (D : V →ₗ[ℂ] V) : Prop :=
  ∀ (u w u' : Word V) (χ : Test), Disjoined (u ++ w ++ u') → Shell χ w (u ++ u') → shellFlux W J χ (u ++ w ++ u') = ((hits o D w).map fun z => W (parW o u ++ z ++ u')).sum

/-- `χ₂` is one near the fields of `w`, `χ₁` is one near the support of `χ₂`, and both vanish near the fields of `u`. -/
structure Nested (χ₁ χ₂ : Test) (w u : Word V) : Prop where
  outer : Shell χ₁ w u
  inner : Shell χ₂ w u
  one : ∀ x ∈ tsupport χ₂, ∀ᶠ x' in 𝓝 x, χ₁ x' = 1

/-- The two nested shells: `J` outside, `K` inside. -/
def nested (W : Word V → ℂ) (J K : Fin 4 → V) (χ₁ χ₂ : Test) (w : Word V) : ℂ := ∑ μ, ∑ ν, wt μ * wt ν * W ((J μ, der μ χ₁) :: (K ν, der ν χ₂) :: w)

/-- The two shells give first `D'`, then `D`. -/
def DoubleFlux (o : Ops V) (W : Word V → ℂ) (J : Fin 4 → V) (D : V →ₗ[ℂ] V) (K : Fin 4 → V) (D' : V →ₗ[ℂ] V) : Prop :=
  ∀ (u w u' : Word V) (χ₁ χ₂ : Test), Disjoined (u ++ w ++ u') → Nested χ₁ χ₂ w (u ++ u') →
    nested W J K χ₁ χ₂ (u ++ w ++ u') = (((hits o D' w).flatMap (hits o D)).map fun z => W (u ++ z ++ u')).sum

/-- Two variations at different fields cancel between the two orders. -/
def Cross (o : Ops V) (W : Word V → ℂ) (D D' : V →ₗ[ℂ] V) : Prop :=
  ∀ u w u' : Word V, Disjoined (u ++ w ++ u') →
    (((hits o D' w).flatMap (hits o D)).map fun z => W (u ++ z ++ u')).sum + (((hits o D w).flatMap (hits o D')).map fun z => W (u ++ z ++ u')).sum =
      ((spots (D ∘ₗ D' + D' ∘ₗ D) w).map fun z => W (u ++ z ++ u')).sum

/-- The label of the algebra, with coefficients `s` for the derivatives. -/
def defect (d : Fin 4 → V →ₗ[ℂ] V) (D D' : V →ₗ[ℂ] V) (s : Fin 4 → ℂ) : V →ₗ[ℂ] V := D ∘ₗ D' + D' ∘ₗ D - ∑ μ, s μ • d μ

/-- The field of `A v` vanishes for `v ∈ M`, beside the words of `N`. -/
def Vanishes (W : Word V → ℂ) (M N : Submodule ℂ V) (A : V →ₗ[ℂ] V) : Prop :=
  ∀ (u u' : Word V) (v : V) (f : Test), v ∈ M → LabelsIn N (u ++ u') → Disjoined (u ++ (v,f) :: u') → W (u ++ (A v,f) :: u') = 0

/-- Smeared words from the functions: integration in one more variable, continuity at different points, and integration by parts. -/
def CalcNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V), SmearedLaws W → MoveLaw W → Smooth W G → QuarterAngles o G → Cone.Derives G d → Calc o W G d

/-- `Current/StarFlows.lean` with the right angles only; also the conservation and the parity. -/
def StarNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V), QuarterAngles o G → Cone.Derives G d → Cone.Flows o G d J D →
    Carrier o G d J D ∧ Carrier o G d (fun μ => o.star (J μ)) (o.adjointVariation D)

/-- The divergence theorem for each position of the fields, then integration over the positions. -/
def FieldNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V), Smooth W G → Cone.Derives G d → Calc o W G d → Carrier o G d J D → FieldFlux o W J D

/-- A sum over the fields; the flux through a surface around no field is zero by the conservation. -/
def WordNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V), Calc o W G d → Carrier o G d J D → FieldFlux o W J D → WordFlux o W J D

def DoubleNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J K : Fin 4 → V) (D D' : V →ₗ[ℂ] V), Calc o W G d → Carrier o G d J D → Carrier o G d K D' →
    WordFlux o W J D → WordFlux o W K D' → DoubleFlux o W J D K D'

def CrossNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (D D' : V →ₗ[ℂ] V), Calc o W G d →
    (∀ v, IsNull G (o.par (D v) + D (o.par v))) → (∀ v, IsNull G (o.par (D' v) + D' (o.par v))) → Cross o W D D'

/-- The fields beside `A v` are replaced one after the other. -/
def SideNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ) (M : Submodule ℂ V) (A : V →ₗ[ℂ] V), Approximated W M → Vanishes W M M A → Vanishes W M ⊤ A

/-- The field `(v,f)` is replaced beside the two shells and the derivatives of the other fields. -/
def PassNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (M : Submodule ℂ V) (J K : Fin 4 → V) (D D' : V →ₗ[ℂ] V) (s : Fin 4 → ℂ), Calc o W G d → Approximated W M →
    DoubleFlux o W J D K D' → DoubleFlux o W K D' J D → Cross o W D D' → Vanishes W M ⊤ (defect d D D' s) → Vanishes W ⊤ ⊤ (defect d D D' s)

omit [AddCommGroup V] [Module ℂ V] in
theorem relabel {u u' : Word V} {a b : V} {f : Test} (h : Disjoined (u ++ (a,f) :: u')) : Disjoined (u ++ (b,f) :: u') := by
  simp only [Disjoined, List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at h ⊢
  refine ⟨?_, h.2.1, h.2.2.1, ?_⟩
  · rintro e (he | rfl | he)
    · exact h.1 e (.inl he)
    · exact h.1 (a,f) (.inr (.inl rfl))
    · exact h.1 e (.inr (.inr he))
  · rintro x hx e (rfl | he)
    · exact h.2.2.2 x hx (a,f) (.inl rfl)
    · exact h.2.2.2 x hx e (.inr he)

/-- Both relations, from the nodes. -/
theorem compose (law : LawNode) (move : MoveNode) (calc' : CalcNode) (star : StarNode) (field : FieldNode) (word : WordNode) (double : DoubleNode) (cross : CrossNode) (side : SideNode) (pass : PassNode) : AlgebraFromLower := by
  intro V _ _ o o' j W p S d δ z y P L T hd hc hf M hM hA
  have g := pointsFromWords V o W p S P L
  have Q : QuarterAngles o (pointsOf W) := quarterFromPeriods V o _ p S P ⟨fun w hw => by rw [← g.2 w hw.disjoined]; exact L.limit w hw.disjoined, g.1⟩
  have sm : Smooth W (pointsOf W) := ⟨g.1, g.2⟩
  have dv : Cone.Derives (pointsOf W) d := hd
  have mv := move V o W p S P L.limit
  have cl := calc' V o W _ d (law V o W p S P L.limit).1 mv sm Q dv
  have fl (α : Fin 2) : Cone.Flows o (pointsOf W) d (fun μ => j (current z y μ (Fin.castAdd 2 α))) (δ α) := ⟨fun μ => Cone.oddCurrentNode V o o' j z y T μ _, hc _, hf α⟩
  have main {J K : Fin 4 → V} {D D' : V →ₗ[ℂ] V} (cJ : Carrier o (pointsOf W) d J D) (cK : Carrier o (pointsOf W) d K D') (s : Fin 4 → ℂ) (h : Vanishes W M M (defect d D D' s)) : ∀ v, IsNull (pointsOf W) (defect d D D' s v) := by
    have w₁ := word V o W _ d J D cl cJ (field V o W _ d J D sm dv cl cJ)
    have w₂ := word V o W _ d K D' cl cK (field V o W _ d K D' sm dv cl cK)
    have t := pass V o W _ d M J K D D' s cl hA (double V o W _ d J K D D' cl cJ cK w₁ w₂) (double V o W _ d K J D' D cl cK cJ w₂ w₁) (cross V o W _ d D D' cl cJ.anti cK.anti) (side V W M _ hA h)
    exact fun v => cl.isNull _ fun u u' f h => t u u' v f trivial (fun _ _ => trivial) (relabel h)
  have split {u u' : Word V} {v : V} {f : Test} (hv : v ∈ M) (h : LabelsIn M (u ++ u')) : LabelsIn M (u ++ (v,f) :: u') := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact h e (List.mem_append_left _ he)
    · rcases List.mem_cons.1 he with rfl | he
      · exact hv
      · exact h e (List.mem_append_right _ he)
  have e (α β : Fin 2) (v : V) : defect d (δ α) (o.adjointVariation (δ β)) (fun μ => 2 * (sigma μ α β * wt μ)) v =
      δ α (o.adjointVariation (δ β) v) + o.adjointVariation (δ β) (δ α v) - (2:ℂ) • ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) • d μ v := by
    simp only [defect, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, wt, Flux.Bump.weight]
  have e' (α β : Fin 2) (v : V) : defect d (δ α) (δ β) 0 v = δ α (δ β v) + δ β (δ α v) := by simp [defect]
  refine ⟨fun α β v => ?_, fun α β v => ?_⟩
  · rw [← e]
    exact main (star V o _ d _ (δ α) Q dv (fl α)).1 (star V o _ d _ (δ β) Q dv (fl β)).2 _ (fun u u' v f hv hl h => by rw [e]; exact hM.mixed α β u u' v f (split hv hl) h) v
  · rw [← e']
    exact main (star V o _ d _ (δ α) Q dv (fl α)).1 (star V o _ d _ (δ β) Q dv (fl β)).1 _ (fun u u' v f hv hl h => by rw [e']; exact hM.zero α β u u' v f (split hv hl) h) v

end
end TargetReconstruction.LowerAlgebra
