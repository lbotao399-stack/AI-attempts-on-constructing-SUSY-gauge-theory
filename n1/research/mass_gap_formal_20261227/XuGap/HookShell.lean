import XuGap.HookStress

/-!
# Shell bounds and strict timelike decay for the Hermitian real tensor
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {P B : ℝ → H →L[ℂ] H} {o : D} {T : ShellTranslations P (o : H)}
    {r : EnergyCut (G.P 0) B} {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H}
    {A A' : CompressedSpinor H} {v : ℂ} {S κ : ℝ} {l : ℂ} {U : SpinStress V}
    {O W : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : V →ₛₗ[starRingEnd ℂ] V}
    (m : TensorMotion O W F r o T X A A' S v)
    (h : FieldDagger F L) (ht : ∀ x y, L (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I) (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f)

include m h ht hk ha hl hc in
theorem TensorMotion.real_component (μ ν ρ : Fin 4) :
    L (cartesian (F.tensor U κ l) μ ν ρ) = cartesian (F.tensor U κ l) μ ν ρ ∧
    ShellEstimate P o S 5 (3/2)
      (lowShell (T.read χ.test (X (cartesian (F.tensor U κ l) μ ν ρ)))) := by
  refine ⟨h.tensor ht hl κ μ ν ρ,shellClass_zero_iff.mp ?_⟩
  let K := (shellClass P (o : H) S 5 (3/2)).comp ((T.read χ.test).comp X)
  exact cartesian_zero K (F.tensor U κ l)
    (fun x y z => shellClass_zero_iff.mpr
      (m.component χ hc (h.both ht hk ha) hl x y z)) μ ν ρ

include m h ht hk ha hl hc in
theorem TensorMotion.adjoint_component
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
theorem TensorMotion.real_bound :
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

#print axioms XuGap.TensorMotion.real_component
#print axioms XuGap.TensorMotion.adjoint_component
#print axioms XuGap.TensorMotion.real_bound

end XuGap
