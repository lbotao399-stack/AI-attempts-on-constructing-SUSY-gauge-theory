import XuGap.BoostDerivative

/-!
# A single scalar relation and the equivariant Euclidean mean

Spin assumptions concern the projected source space, the action on
translations and the Wilson tensors at positive separation. The spin of
the discrepancy and the exact primitive at the collision are consequences.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}
variable {Ω A B I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
  {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart} {n m : ℕ} {z : WeylPair}
variable {l : V}
variable {g : DottedFrame S (conj u) (F.rightHook.q (oppositeColumn u))}
  {β : PointBoost (F.rightHook.q (oppositeColumn u))}
  {Φ : AngularWord P Unit}

variable {r₀ : ScalarRoot C s l L S Φ} {a₀ : MeanWard F u Φ}
  {ρ : PointRotation (F.rightHook.q (oppositeColumn u))}


structure CollisionSpin (r₀ : ScalarRoot C s l L S Φ) (a₀ : MeanWard F u Φ)
    (g : DottedFrame S (conj u) (F.rightHook.q (oppositeColumn u)))
    (β : PointBoost (F.rightHook.q (oppositeColumn u)))
    (ρ : PointRotation (F.rightHook.q (oppositeColumn u))) : Prop where
  fixed : ∀ v ∈ ({Φ.part L (),l} : Set V), g.act v = v
  left : MeanCovariant a₀.U u ρ.act (1/2)
  odd : MeanCovariant a₀.U u β.parity (-1)
  boost : ∀ t, MeanCovariant a₀.U u (β.act t) (Real.exp (t*(3/2)))
  scalar : ∀ v, ρ.act (g.Y v) = 0
  parity : ∀ v, β.parity (g.Y v) = -g.Y v
  half : ∀ v, β.Weight (1/2) (g.Y v)
  spin : ∀ v, ρ.act (F.nullD u v) = (1/2:ℂ) • F.nullD u v + F.nullD u (ρ.act v)
  even : ∀ v, β.parity (F.nullD u v) = F.nullD u (β.parity v)
  shift : ∀ t v, β.act t (F.nullD u v) = (Real.exp t : ℂ) • F.nullD u (β.act t v)

variable (h : CollisionSpin r₀ a₀ g β ρ) (src : ScalarSource C s l)

include h src in
theorem CollisionSpin.select :
    ∃ X, meanComponent L a₀.U u = F.nullD u (S.fundamental r₀.Y (conj u)) +
      F.rightHook.q (oppositeColumn u) X + F.nullD u (g.higher r₀.Y) ∧
        β.Weight 2 X ∧ β.parity X = X := by
  have e := ρ.null_identity src (r₀.at_frame g h.fixed) (a₀.translation L)
    (h.left.part L) (by rw [h.spin,h.scalar,map_zero,add_zero])
  exact β.translation_primitive g r₀.Y (F.nullD u) _ e (fun t => (h.boost t).part L)
    (by simpa using h.odd.part L) (h.half _) (h.parity _) h.shift h.even

def CollisionSpin.primitive : V := (h.select src).choose

theorem CollisionSpin.identity :
    meanComponent L a₀.U u = F.nullD u (S.fundamental r₀.Y (conj u)) +
      F.rightHook.q (oppositeColumn u) (h.primitive src) + F.nullD u (g.higher r₀.Y) :=
  (h.select src).choose_spec.1

theorem CollisionSpin.weights :
    β.parity (h.primitive src) = h.primitive src ∧ β.Weight 2 (h.primitive src) :=
  ⟨(h.select src).choose_spec.2.2,(h.select src).choose_spec.2.1⟩

#print axioms XuGap.CollisionSpin.select
#print axioms XuGap.CollisionSpin.identity
#print axioms XuGap.CollisionSpin.weights

end XuGap
