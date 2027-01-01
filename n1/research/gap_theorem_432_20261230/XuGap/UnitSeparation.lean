import XuGap.DirectionalMatch
import XuGap.RadialDescent
import XuGap.UnitPrimitive

/-!
# Unit separation, Xu §5 and Appendix B.3

Fix w, one reference primitive, and both first displacement words
before choosing the null spinor. Their sum K is linear on the entire
dotted spinor space. Both weighted spaces may depend on a common
finite tensor list. Compatibility of the actions is used only on
the displayed point fields.
-/

open Filter

noncomputable section

namespace XuGap

variable {Ω A B I V Z E H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ H] [CompleteSpace H]
  {P : Separated I V}

structure UnitGradient (D : AngularExpansion Ω A B) (J : DottedSpin V Z)
    (P : Separated I V) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  w : Ω
  v : V
  i : V →ₗ[ℂ] E
  N : AngularWord P (B × Z)
  L : B → I → ℝ → Z →ₗ[ℂ] ℂ
  hL : ∀ b j z, N.test (b,z) j =ᶠ[atTop] fun t => L b j t z
  ray : Z → WilsonWord E
  lin : ℝ → Z →ₗ[ℂ] E
  hlin : ∀ z t, 0 ≤ t → (ray z).field t = lin t z

variable {D : AngularExpansion Ω A B} {J : DottedSpin V Z}
  (K : UnitGradient D J P E) (F : FinitePart)

def UnitGradient.angular : Z →ₗ[ℂ] V := K.N.linear F (D.lift K.w) K.L K.hL

variable {R : RotationFields V} {z : Z} (g : DottedFrame J z R.q) (u : Fin 2 → ℂ)

end XuGap
