import XuGap.UnfilteredCircle

/-!
# From unfiltered displacement and the three field families to a circle

The same linear primitive is used at every momentum test and spinor.
The integrated interval can collapse to zero at the unit cutoff.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {O V : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} {Ω : H} {E s t : ℝ}
    {T : ShellTranslations S.interiorCut Ω}
    {u : WeylPair} {w v : Momentum} {c : ℂ} {R : ℝ}
    {Q : ℝ → H →L[ℂ] H} {M : ℝ → ℝ → H →L[ℂ] H}
    {W : ℝ → H →L[ℂ] H} {χ : CompactTransfer}
    {J : Momentum ≃ₗᵢ[ℝ] Momentum}
variable {A : CompressedSpinor H} {z : WeylPair} {p : CirclePrimitive O H}
    (d : UnfilteredRay O V S T A c w p z u Q)


structure RayFields (d : UnfilteredRay O V S T A c w p z u Q) where
  moving : PairFields S Ω u d.M d.W
  high : HighPoints S Ω d.Y
  K : ℝ
  fixed : EvenShellFamily S.interiorCut Ω 2 K (spinRay u)
    (fun E x => S.fullShift E x (d.Z E))

variable (a : RayFields d) (hT : ∀ e x, T.shift e x = S.fullShift e (J x))
    (ht : ∀ k, J k 0 = k 0) (hv : J (spinRay z) = spinRay u)
    (hq : ∀ E, 0 < E → Commute (S.cut E) (Q E) ∧ ∀ x, Commute (S.move x) (Q E))
    (hb : ∀ E, 0 < E → E ≤ 1 → ‖Q E‖ ≤ 2*√E ∧ Q E Ω = 0 ∧ Commute (S.interiorCut E) (Q E))

include a hT ht hv hq hb in
theorem UnfilteredRay.circle (χ : CompactTransfer) (R : ℝ) :
    Nonempty (CircleMotion O V T R A c w p.total z χ) := by
  refine ⟨{
    Q := Q
    charge := hb
    M := fun E s t => T.filterAt χ.test E s (d.M E t)
    W := fun E s => T.filterAt χ.test E s (d.W E)
    Z := fun E s => T.filterAt χ.test E s (d.Z E)
    Y := fun E s => T.filterAt χ.test E s (bandTranslate (rayMomentum S E u) (d.Y E))
    pair := d.pair.frame a.moving hT ht hv hq χ R
    terms := a.high.unit hT ht hv a.fixed χ R
    g := fun E s => (p.g E).measure (T.filterAt χ.test E s)
    B := fun E s => (T.filterAt χ.test E s).toLinearMap.comp (p.B E)
    N := fun E s y t => T.filterAt χ.test E s (p.N E y t)
    limit := fun E he hu s _ _ y =>
      (p.g E).measuredLimit (T.filterAt χ.test E s) (p.limit E he hu y)
    site := ?_
    start := fun _ he hu s _ _ => d.initial hT hq χ he hu s
    plus := fun _ he hu s _ _ => d.right hT hq χ he hu s
    minus := fun _ he hu s _ _ => d.left hT hq χ he hu s
    primitive := fun _ he hu s _ _ => p.read T χ he hu s _
    generator := fun _ he _ => S.derivative_axes J u he hv hT _
  }⟩
  intro E he hu s _ _
  exact (p.g E).measure_realizes (T.filterAt χ.test E s) (d.pair.motion E he hu)
    (S.translation_axes J u he hT χ.test s)
    (S.charge_axes J he hT (hq _ he).1 (hq _ he).2 χ.test s) (d.site E he hu)

#print axioms XuGap.UnfilteredRay.circle

end XuGap
