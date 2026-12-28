import XuGap.NativeCommonShellTransport947
import XuGap.CollisionDescent

noncomputable section
namespace XuGap
open Filter
variable {V W I Z A B Ω E : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : Separated I W} {D : AngularExpansion Ω A B} {S : DottedSpin W Z}

def UnitGradient.onFaithful (K : UnitGradient D S P E) (e : V ≃ₗ[ℂ] W) :
    UnitGradient D (S.onFaithful e) (P.onFaithful e) E where
  w := K.w
  v := e.symm K.v
  i := K.i.comp e.toLinearMap
  N := K.N.onFaithful e
  L := K.L
  hL := K.hL
  ray := K.ray
  lin := K.lin
  hlin := K.hlin

@[simp] theorem UnitGradient.onFaithful_angular (K : UnitGradient D S P E)
    (e : V ≃ₗ[ℂ] W) (F : FinitePart) (z : Z) :
    e ((K.onFaithful e).angular F z) = K.angular F z := by
  change e ((K.N.onFaithful e).part F (D.lift K.w,z)) =
    K.N.part F (D.lift K.w,z)
  exact AngularWord.onFaithful_part K.N e F _

@[simp] theorem DottedFrame.onFaithful_Y {z : Z} {q : Module.End ℂ W}
    (G : DottedFrame S z q) (e : V ≃ₗ[ℂ] W) (v : V) :
    e ((G.onFaithful e).Y v) = G.Y (e v) := by
  simp [DottedFrame.Y,DottedFrame.onFaithful,DottedSpin.onFaithful]

@[simp] theorem DottedFrame.onFaithful_higher {z : Z} {q : Module.End ℂ W}
    (G : DottedFrame S z q) (e : V ≃ₗ[ℂ] W) (v : V) :
    e ((G.onFaithful e).higher v) = G.higher (e v) := by
  simp [DottedFrame.higher,DottedSpin.onFaithful]

@[simp] theorem meanComponent_onFaithful (F : FinitePart)
    (U : Fin 2 → AngularWord P Unit) (e : V ≃ₗ[ℂ] W) (u : Fin 2 → ℂ) :
    e (meanComponent F (fun i => (U i).onFaithful e) u) = meanComponent F U u := by
  simp [meanComponent]

variable {T Y I' : Type*}
  [AddCommGroup T] [Module ℂ T] [AddCommGroup Y] [Module ℂ Y]
  {K : UnitGradient D S P E} {F : FinitePart} {R : RotationFields W}
  {A' : RotationTests T} {φ : T →ₗ[ℂ] W →ₗ[ℂ] Y}
  {sh : RotationShell R A' φ I'} {z : Z} {g : DottedFrame S z R.q}
  {β : PointBoost R.q} {u : Fin 2 → ℂ}

def CollisionDescent.onFaithful (h : CollisionDescent K F g u β sh)
    (e : V ≃ₗ[ℂ] W) :
    CollisionDescent (K.onFaithful e) F (g.onFaithful e) u
      (β.onFaithful e) (sh.onFaithful e) where
  Φ := h.Φ.onFaithful e
  U i := (h.U i).onFaithful e
  one := e.symm h.one
  ξ := h.ξ
  scalar := by
    apply e.injective
    simpa [DottedSpin.onFaithful,UnitGradient.onFaithful] using h.scalar
  target := by
    apply e.injective
    simpa [DottedSpin.onFaithful] using h.target
  invariant := by
    apply e.injective
    simpa [DottedFrame.onFaithful] using h.invariant
  Q := h.Q
  L := h.L
  move_q i v := by simpa [RotationFields.onFaithful] using h.move_q i (e v)
  move_p i j v := by simpa [RotationFields.onFaithful] using h.move_p i j (e v)
  descent i j := h.descent i j
  constant i := by
    apply e.injective
    simpa [RotationFields.onFaithful] using h.constant i
  t := h.t
  nonzero := h.nonzero
  spin_U i := by
    apply e.injective
    simpa [RotationShell.onFaithful] using h.spin_U i
  spin_Y i := by
    apply e.injective
    simpa [RotationShell.onFaithful,RotationFields.onFaithful,UnitGradient.onFaithful] using h.spin_Y i
  weight_U := by
    apply (PointBoost.onFaithful_weight β e _ _).mpr
    simpa using h.weight_U
  odd_U := by
    apply e.injective
    simpa [PointBoost.onFaithful] using h.odd_U
  weight_Y := by
    apply (PointBoost.onFaithful_weight β e _ _).mpr
    simpa [UnitGradient.onFaithful] using h.weight_Y
  odd_Y := by
    apply e.injective
    simpa [PointBoost.onFaithful,UnitGradient.onFaithful] using h.odd_Y
  derivative t v := by
    apply e.injective
    simpa [PointBoost.onFaithful,RotationFields.onFaithful_along] using h.derivative t (e v)
  even_p v := by
    apply e.injective
    simpa [PointBoost.onFaithful,RotationFields.onFaithful_along] using h.even_p (e v)

#print axioms XuGap.UnitGradient.onFaithful
#print axioms XuGap.UnitGradient.onFaithful_angular
#print axioms XuGap.DottedFrame.onFaithful_Y
#print axioms XuGap.DottedFrame.onFaithful_higher
#print axioms XuGap.meanComponent_onFaithful
#print axioms XuGap.CollisionDescent.onFaithful
end XuGap
