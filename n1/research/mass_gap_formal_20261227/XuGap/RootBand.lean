import XuGap.ShiftBand

/-!
# The exact root multiplier and the common gradient on a spectral shell
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap FourierTransform
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ → H →L[ℂ] H} {Ω : H} {S : JointSpectrum H} {E s : ℝ}

variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] (X : ContinuumSector S Λ ι)
  {Q : ℝ → H →L[ℂ] H}

variable (χ : CompactTransfer)

theorem ContinuumSector.read_charge (h : BandFamily S Q) (he : 0 < E)
    (p : Bool) (s : ℝ) (A : H →L[ℂ] H) :
    X.shell.bandRead χ.test E s (bandAct (Q E) p A) =
      bandAct (Q E) p (X.shell.bandRead χ.test E s A) :=
  X.shell.bandRead_map _ _ _ _ _ (X.shift_charge h he p A)

theorem ContinuumSector.read_gradient (he : 0 < E) (hs : 0 < s)
    (K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H) (u z : WeylPair) :
    X.shell.bandRead χ.test E s (S.rayAct u E (K z E)) =
      X.shell.gradient K z (χ.directional (spinRay u)).test E s := by
  rw [JointSpectrum.rayAct,X.shell.bandRead_map _ _ _ _ _ (X.shift_charge ((X.ray_family u).scale descentPhase)
    he false (K z E))]
  exact X.shell.derivative (K := K) (z := z) χ _ (S.rayAct u E) he hs (X.shift_null he u (K z E))

theorem ContinuumSector.read_root (he : 0 < E) (hs : 0 < s)
    (A : CompressedSpinor H) (v : ℂ) (u : WeylPair) (w : Momentum) :
    X.shell.bandRead χ.test E s
      (v • (X.shell.orbit A u E ((1/2:ℝ) • w) + X.shell.orbit A u E (-((1/2:ℝ) • w)))) =
      shellRead (χ.root v ((s*E) • w)).test (s*E) (X.shell.orbit A u E) := by
  have h : RegularBand (X.shell.orbit A u E) := X.shell.regular E _
  rw [map_smul,map_add,← shell_root χ v w h (mul_pos hs he)]
  simp only [X.shell.bandRead_apply,ShellTranslations.orbit,X.shift_pair]

#print axioms XuGap.ContinuumSector.read_charge
#print axioms XuGap.ContinuumSector.read_gradient
#print axioms XuGap.ContinuumSector.read_root

end XuGap
