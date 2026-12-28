import XuGap.PhysicalPair

/-!
# The two unit-separation terms before the shell test

Each high-spin summand can use its own boost axis. Only the derivative
is common. It is taken along the chosen null direction.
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

variable {Z Y : ℝ → H →L[ℂ] H}

structure HighPoints (S : JointSpectrum H) (Ω : H) (Y : ℝ → H →L[ℂ] H) where
  n : ℕ
  j : Fin n → ℝ
  weight : ∀ i, 3/2 ≤ j i
  L : Fin n → ℝ
  c : Fin n → ℂ
  A : Fin n → ℝ → H →L[ℂ] H
  point : ∀ i, OddShellFamily S.interiorCut Ω (j i) (L i) (fun E x => S.fullShift E x (A i E))
  value : ∀ E, 0 < E → E ≤ 1 → Y E = ∑ i, c i • A i E

variable (b : HighPoints S Ω Y)
    (hT : ∀ e x, T.shift e x = S.fullShift e (J x))
    (ht : ∀ k, J k 0 = k 0) (hv : J v = spinRay u)

omit [CompleteSpace H] in
include ht hT in
theorem HighPoints.axis (i : Fin b.n) :
    Nonempty (OddShellFamily S.interiorCut Ω (b.j i) (b.L i)
      (fun E x => T.shift E x (b.A i E))) := by
  simp only [hT]
  exact ⟨(b.point i).reframe J ht⟩

omit [CompleteSpace H] in
theorem RegularBand.post {A : Momentum → H →L[ℂ] H} (a : RegularBand A)
    (F : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) :
    RegularBand (fun x => F (A x)) := by
  obtain ⟨k,h⟩ := a.bdd
  exact ⟨F.continuous.comp a.cont,‖F‖*k,fun x =>
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _))⟩

omit [CompleteSpace H] in
include hT in
theorem HighPoints.measured (χ : CompactTransfer) (u : WeylPair)
    (he : 0 < E) (hu : E ≤ 1) (s : ℝ) :
    T.filterAt χ.test E s (bandTranslate (rayMomentum S E u) (Y E)) =
      ∑ i, b.c i • shellRead χ.test (s*E)
        (fun x => bandTranslate (rayMomentum S E u) (T.shift E x (b.A i E))) := by
  rw [b.value E he hu]
  simp only [map_sum,map_smul,ShellTranslations.filterAt_apply,hT,S.full_translation u he]

def HighPoints.unit (b : HighPoints S Ω Y)
    (hT : ∀ e x, T.shift e x = S.fullShift e (J x))
    (ht : ∀ k, J k 0 = k 0) (hv : J v = spinRay u)
    {K : ℝ} (z : EvenShellFamily S.interiorCut Ω 2 K (spinRay u)
      (fun E x => S.fullShift E x (Z E))) (χ : CompactTransfer) (R : ℝ) :
    UnitTerms S.interiorCut Ω R χ v
      (fun E s => T.filterAt χ.test E s (Z E))
      (fun E s => T.filterAt χ.test E s (bandTranslate (rayMomentum S E u) (Y E))) where
  X E x := S.fullShift E (J x) (Z E)
  K := K
  frame := z.reframe J ht hv
  exactPart := by intros; simp only [ShellTranslations.filterAt_apply,hT]
  n := b.n
  j := b.j
  weight := b.weight
  L := b.L
  c := b.c
  A i E x := T.shift E x (b.A i E)
  B i E x := bandTranslate (rayMomentum S E u) (T.shift E x (b.A i E))
  point i := (b.axis hT ht i).some
  regular i E _ _ := (T.regular E (b.A i E)).post _
  deriv i E he _ := S.derivative_axes J u he hv hT (b.A i E)
  high _ he hu s _ _ := b.measured hT χ u he hu s

#print axioms XuGap.HighPoints.axis
#print axioms XuGap.RegularBand.post
#print axioms XuGap.HighPoints.measured

end XuGap
