import XuGap.HookShell
import XuGap.ActualRootedCurlAction

/-!
# From both circle estimates to every real tensor component
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

section RootedComponents
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {P B : ℝ → H →L[ℂ] H} {o : D} {T : ShellTranslations P (o : H)}
    {r : EnergyCut (G.P 0) B} {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H}
    {A A' : CompressedSpinor H} {v : ℂ} {S κ : ℝ} {l : ℂ} {U : SpinStress V}

/-- Common realizations of the two chiral sets of motion data. -/
structure RootedTensorMotion
    (F : PointMultiplet G V τ) (r : EnergyCut (G.P 0) B) (o : D)
    (T : ShellTranslations P (o : H)) (X : V →ₗ[ℂ] ℝ → H →L[ℂ] H)
    (A A' : CompressedSpinor H) (S : ℝ) (v : ℂ) where
  joint : JointInterior G r P
  vacuum : G.P 0 o = 0
  nonzero : v ≠ 0
  first : HookOrbit F.rightHook T X A (G.bandQ r) (-1/(2*F.cX))
  other : HookOrbit F.leftHook T.reflect X A' (G.bandBar r) (-1/(2*conj F.cX))
  rightBand : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u)
  leftBand : ∀ u, spinRay u 0 = 1 → T.reflect.Carries (T.reflect.orbit A' u)
  rightData : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → T.RootedGradient S A v w
  leftData : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
    T.reflect.RootedGradient S A' (conj v) w

variable (m : RootedTensorMotion F r o T X A A' S v) (χ : CompactTransfer)
    (hc : 0 ∉ tsupport χ.f)

include m hc in
theorem RootedTensorMotion.first_bound (i : Fin 2) (z : WeylPair) :
    ShellEstimate P o S 5 (3/2)
      (lowShell (T.read χ.test (X (F.Q i (F.rightHook.currentCurl z))))) := by
  exact m.first.action_estimate χ i z (m.joint.rooted_curl_action o m.vacuum i m.nonzero
    m.rightBand m.rightData χ hc (spinUnit 0) (spinUnit 1) z).1

include m hc in
theorem RootedTensorMotion.other_bound (i : Fin 2) (z : WeylPair) :
    ShellEstimate P o S 5 (3/2)
      (lowShell (T.read χ.test (X (F.bar i (F.leftHook.currentCurl z))))) := by
  rw [← T.reflect_read χ]
  have k : conj v ≠ 0 := by simpa using m.nonzero
  exact m.other.action_estimate χ.reflect i z (m.joint.rooted_curl_action o m.vacuum i k
    m.leftBand m.leftData χ.reflect (CompactTransfer.reflect_away hc)
      (spinUnit 0) (spinUnit 1) z).2

include m hc in
theorem RootedTensorMotion.component (h : StressPair F U κ) (hl : l = Complex.I ∨ l = -Complex.I)
    (x y z : SpinSlot) :
    ShellEstimate P o S 5 (3/2)
      (lowShell (T.read χ.test (X (F.tensor U κ l x y z)))) := by
  let L := (shellClass P (o : H) S 5 (3/2)).comp ((T.read χ.test).comp X)
  exact shellClass_zero_iff.mp (h.detects hl L
    (fun i u => shellClass_zero_iff.mpr (m.first_bound χ hc i u))
    (fun i u => shellClass_zero_iff.mpr (m.other_bound χ hc i u)) x y z)

#print axioms XuGap.RootedTensorMotion.first_bound
#print axioms XuGap.RootedTensorMotion.other_bound
#print axioms XuGap.RootedTensorMotion.component

end RootedComponents

section RootedReal
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {P B : ℝ → H →L[ℂ] H} {o : D} {T : ShellTranslations P (o : H)}
    {r : EnergyCut (G.P 0) B} {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H}
    {A A' : CompressedSpinor H} {v : ℂ} {S κ : ℝ} {l : ℂ} {U : SpinStress V}
    {L : V →ₛₗ[starRingEnd ℂ] V}
    (m : RootedTensorMotion F r o T X A A' S v)
    (h : FieldDagger F L) (ht : ∀ x y, L (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I) (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f)

include m h ht hk ha hl hc in
theorem RootedTensorMotion.real_component (μ ν ρ : Fin 4) :
    L (cartesian (F.tensor U κ l) μ ν ρ) = cartesian (F.tensor U κ l) μ ν ρ ∧
    ShellEstimate P o S 5 (3/2)
      (lowShell (T.read χ.test (X (cartesian (F.tensor U κ l) μ ν ρ)))) := by
  refine ⟨h.tensor ht hl κ μ ν ρ,shellClass_zero_iff.mp ?_⟩
  let K := (shellClass P (o : H) S 5 (3/2)).comp ((T.read χ.test).comp X)
  exact cartesian_zero K (F.tensor U κ l)
    (fun x y z => shellClass_zero_iff.mpr
      (m.component χ hc (h.both ht hk ha) hl x y z)) μ ν ρ

include m h ht hk ha hl hc in
theorem RootedTensorMotion.adjoint_component
    (hadj : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ x v,
      ContinuousLinearMap.adjoint (T.shift E x (X v E)) = T.shift E x (X (L v) E))
    (μ ν ρ : Fin 4) :
    ShellEstimate P o S 5 (3/2)
      (lowShell (fun E s => ContinuousLinearMap.adjoint
        (T.read χ.test (X (cartesian (F.tensor U κ l) μ ν ρ)) E s))) := by
  have a := m.real_component h ht hk ha hl χ.reverse (CompactTransfer.reverse_away hc) μ ν ρ
  apply lowShell_congr a.2
  intro E he hu s _ _
  let w := cartesian (F.tensor U κ l) μ ν ρ
  have g := T.adjoint_read χ E s (X w) (X (L w)) (fun x => hadj E he (by linarith) x w)
  rw [show L w = w from a.1] at g
  exact g.symm

include m h ht hk ha hl hc in
theorem RootedTensorMotion.real_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ μ ν ρ : Fin 4, ∀ E : ℝ, 0 < E → E ≤ 1/8 → ∀ s : ℝ, 0 < s → s ≤ S →
        ‖T.read χ.test (X (cartesian (F.tensor U κ l) μ ν ρ)) E s‖ ≤
          C * E^5 * s^((3:ℝ)/2)) ∧
      ∀ μ ν ρ : Fin 4, ∀ s : ℝ, 0 < s → s ≤ S →
        Tendsto (fun E => ‖P E (T.read χ.test
          (X (cartesian (F.tensor U κ l) μ ν ρ)) E s o)‖ / E^5) (𝓝[>] 0) (𝓝 0) := by
  choose C hn hb hs using fun i : Fin 4 × Fin 4 × Fin 4 =>
    lowShell_estimates (m.real_component h ht hk ha hl χ hc i.1 i.2.1 i.2.2).2
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun _ _ => hn _),?_,fun μ ν ρ => hs (μ,ν,ρ)⟩
  intro μ ν ρ E he hu s hpos hlim
  refine (hb (μ,ν,ρ) E he hu s hpos hlim).trans ?_
  have gl : C (μ,ν,ρ) ≤ ∑ i, C i := Finset.single_le_sum
    (f := C) (fun i _ => hn i) (Finset.mem_univ _)
  gcongr

#print axioms XuGap.RootedTensorMotion.real_component
#print axioms XuGap.RootedTensorMotion.adjoint_component
#print axioms XuGap.RootedTensorMotion.real_bound

end RootedReal
end XuGap
