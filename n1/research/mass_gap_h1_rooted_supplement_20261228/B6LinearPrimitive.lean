import XuGap.UnitSeparation

/-!
# A common linear Wilson input and the reference point primitive

All directions use fixed coefficient lists. The linearity in the dotted
direction is derived before taking either finite part.
-/
open Filter Topology MeasureTheory
noncomputable section
namespace XuGap

variable {Ω A B I V Z E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : Separated I V}

/-- The exact ray and error are linear in the dotted direction, with one
common scalar coefficient list. The hypotheses concern the original
weighted ray, not its finite part. -/
def UnitGradient.ofLinearWilson
    (D : AngularExpansion Ω A B) (J : DottedSpin V Z)
    (w : Ω) (v : V) (i : V →ₗ[ℂ] E)
    (n m : ℕ) (c : Fin n → ℝ → ℂ) (a : B → Fin n → Z →ₗ[ℂ] V)
    (r : B → I → ℝ → Z →ₗ[ℂ] ℂ)
    (hr : ∀ b j z, Tendsto (fun t => r b j t z) atTop (𝓝 0))
    (d : Fin m → ℝ → ℂ) (o : Fin m → Z →ₗ[ℂ] E)
    (R : ℝ → Z →ₗ[ℂ] E)
    (hd : ∀ k t, 0 ≤ t → IntervalIntegrable (d k) volume 0 t)
    (hR : ∀ z t, 0 ≤ t → IntervalIntegrable (fun u => R u z) volume 0 t)
    (hmeas : ∀ z, AEStronglyMeasurable (fun t => R t z) (volume.restrict (Set.Ioi 0)))
    (hdecay : ∀ z, ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop,
      ‖R t z‖ ≤ C * Real.exp (-δ*t)) :
    UnitGradient D J P E := by
  let L : B → I → ℝ → Z →ₗ[ℂ] ℂ :=
    fun b j t => (∑ k, c k t • (P.eval j).comp (a b k)) + r b j t
  let lin : ℝ → Z →ₗ[ℂ] E :=
    fun t => (∑ k, d k t • o k) + R t
  refine {
    w := w
    v := v
    i := i
    N := {
      n := n
      c := c
      field := fun bz k => a bz.1 k bz.2
      test := fun bz j t => L bz.1 j t bz.2
      rem := ?_ }
    L := L
    hL := ?_
    ray := fun z => {
      n := m
      c := d
      O := fun k => o k z
      R := fun t => R t z
      local_c := hd
      local_R := hR z
      measurable := hmeas z
      decay := hdecay z }
    lin := lin
    hlin := ?_ }
  · rintro ⟨b,z⟩ j
    convert hr b j z using 1
    funext t
    simp only [L, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, add_sub_cancel_left]
  · intro b j z
    exact Eventually.of_forall fun _ => rfl
  · intro z t ht
    simp only [lin, WilsonWord.field, LinearMap.sum_apply,
      LinearMap.add_apply, LinearMap.smul_apply]

/-- The exact coefficient-level relation on the original primitive is
transported through the fixed frame before the mean collision. -/
theorem PointBoost.reference_mean_primitive
    {T W K : Type*} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W]
    {J : DottedSpin V Z} {R : RotationFields V}
    {A : RotationTests T} {φ : T →ₗ[ℂ] V →ₗ[ℂ] W}
    (S : RotationShell R A φ K) (B : PointBoost R.q)
    (F : FinitePart) (Φ : AngularWord P Unit) (U : Fin 2 → AngularWord P Unit)
    {z : Z} (g : DottedFrame J z R.q) (v : V) (u : Fin 2 → ℂ)
    (one : V) (ξ : ℂ)
    (hΦ : Φ.part F () - ξ • one = J.q v)
    (htarget : J.target (Φ.part F () - ξ • one) = Φ.part F () - ξ • one)
    (hfixed : g.act (Φ.part F () - ξ • one) = Φ.part F () - ξ • one)
    (Q : I → I) (L : Fin 2 → I → I)
    (hq : ∀ j x, P.eval j (R.q x) = P.eval (Q j) x)
    (hp : ∀ i j x, P.eval j (R.p i x) = P.eval (L i j) x)
    (h : ∀ i j, (U i).test () (Q j) =ᶠ[atTop] Φ.test () (L i j))
    (h1 : ∀ i, R.p i one = 0) (t : Fin 2 → ℂ) (ht : ∀ i, t i ≠ 0)
    (hw : ∀ i, S.rotation ((U i).part F ()) = t i • (U i).part F ())
    (hy : ∀ i, S.rotation (R.p i (g.Y v)) = t i • R.p i (g.Y v))
    (hwu : B.Weight (3/2) (meanComponent F U u))
    (hou : B.parity (meanComponent F U u) = -meanComponent F U u)
    (hwy : B.Weight (1/2) (g.Y v)) (hey : B.parity (g.Y v) = -g.Y v)
    (hboost : ∀ t x, B.act t (R.along u x) =
      (Real.exp t : ℂ) • R.along u (B.act t x))
    (hpar : ∀ x, B.parity (R.along u x) = R.along u (B.parity x)) :
    ∃ X, meanComponent F U u = R.along u (J.fundamental v z) +
      R.q X + R.along u (g.higher v) ∧ B.Weight 2 X ∧ B.parity X = X := by
  have hroot := g.project_root v _ hΦ htarget hfixed
  have hm := S.contract_mean F Φ U Q L hq hp h one (g.Y v) ξ hroot h1 t ht hw hy u
  exact B.point_primitive g v u _ hm hwu hou hwy hey hboost hpar

#print axioms XuGap.UnitGradient.ofLinearWilson
#print axioms XuGap.PointBoost.reference_mean_primitive

end XuGap
