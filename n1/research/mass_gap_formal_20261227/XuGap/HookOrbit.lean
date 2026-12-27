import XuGap.HookDirections

/-!
# Differentiating the compressed translation orbit before polarization
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S : ℝ}
    {T : ShellTranslations P Ω} {F : HookFrame V}
    {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {A : CompressedSpinor H}
    {Q : Fin 2 → ℝ → H →L[ℂ] H} {c : ℂ}

/-- The scale c converts the phased current into the normalized a.
The charge relation is only required on the odd curl. -/
structure HookOrbit (F : HookFrame V) (T : ShellTranslations P Ω)
    (X : V →ₗ[ℂ] ℝ → H →L[ℂ] H) (A : CompressedSpinor H)
    (Q : Fin 2 → ℝ → H →L[ℂ] H) (c : ℂ) : Prop where
  factor : c ≠ 0
  current : ∀ i z, A (spinUnit i) z z = c • X (F.q z (F.j i z))
  derivative : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ v u x,
    HasLineDerivAt ℝ (fun y => T.shift E y (X v E))
      (T.shift E x (X (F.direction v u (conj u)) E)) x (spinRay u)
  charge : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ b z x,
    T.shift E x (X (F.Q b (F.currentCurl z)) E) =
      bandAct (Q b E) true (T.shift E x (X (F.currentCurl z) E))

def atShell (E s : ℝ) : (ℝ → ℝ → H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun A := A E s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (h : HookOrbit F T X A Q c) (χ : CompactTransfer) {E s : ℝ}

include h in
theorem HookOrbit.derivative_test (he : 0 < E) (hu : E ≤ 1) (hs : 0 < s)
    (v : V) (i : Fin 2) (z : WeylPair) :
    T.read χ.test (X (F.p i z v)) E s =
      shellFrequency (T.read (χ.symbol (spinUnit i) z).test (X v)) E s := by
  let L := (atShell E s).comp ((T.read χ.test).comp X)
  let R := (atShell E s).comp (shellFrequency.comp (T.readTest (X v)))
  have a (u : WeylPair) :
      (F.direction v).compr₂ L u (conj u) = χ.spinTest.compr₂ R u (conj u) := by
    change T.read χ.test (X (F.direction v u (conj u))) E s =
      shellFrequency (T.read (χ.symbol u (conj u)).test (X v)) E s
    rw [χ.symbol_ray]
    exact shell_derivative_eq (T.regular E _) (T.regular E _)
      (h.derivative E he hu v u) (mul_pos hs he) (χ.directional_apply _)
  have g := spinBilinear_ext _ _ a (spinUnit i) z
  change L (F.direction v (spinUnit i) z) = _ at g
  rw [F.direction_unit] at g
  exact g

variable [CompleteSpace H]

include h in
theorem HookOrbit.charge_test (he : 0 < E) (hu : E ≤ 1)
    (b : Fin 2) (z : WeylPair) (s : ℝ) :
    T.read χ.test (X (F.Q b (F.currentCurl z))) E s =
      bandAct (Q b E) true (T.read χ.test (X (F.currentCurl z)) E s) := by
  let J := bandAct (Q b E) true
  change shellRead χ.test (s*E) (fun x => T.shift E x (X (F.Q b (F.currentCurl z)) E)) =
    J (shellRead χ.test (s*E) (fun x => T.shift E x (X (F.currentCurl z) E)))
  unfold shellRead
  rw [← J.integral_comp_comm ((T.regular E _).integrable _ _)]
  simp only [h.charge E he hu,map_smul,J]

#print axioms XuGap.HookOrbit.derivative_test
#print axioms XuGap.HookOrbit.charge_test

end XuGap
