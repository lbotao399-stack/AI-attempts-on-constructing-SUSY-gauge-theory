import LatticeMove.Correlation
import LatticeDag.Split.Fields.PLocal

/-!
# Statements for the leaf `TorusTranslation`

P is read on the double cover of its period. Conjugation by a seam matrix has order two and these conjugations commute with each other. So the
translated cover configuration is again the cover of a configuration `cmove d U`, with no gauge transformation left over. In the adjoint
representation the seam matrices are diagonal with entries `±1`: the gluino is relabelled with one sign for each site and color. Gauge invariance of
the polynomials is used only for the translation by whole periods.
-/

noncomputable section
namespace Recon.Torus
open LatticeDag LatticeDag.Split LatticeGap LatticeGap.Xi GoT LatticeMove MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01

variable {n : ℕ} [NeZero n]

/-- The cover configuration, translated by `d` and read on one period. -/
def cmove (d : Fin 4 → ℤ) (U : Config n) : Config n := fun l => Magnetic.lift U (shiftSite d (Magnetic.embed l.1), l.2)

/-- The translation of the slots of the period. -/
def cslot (d : Fin 4 → ℤ) : Slot n ≃ Slot n := Equiv.prodCongr (shiftSite d) (Equiv.refl _)

/-- The sign of a color component: the diagonal entry of the transition matrix. -/
def csgn (d : Fin 4 → ℤ) (i : Slot n) : ℂ := (adjColor (Magnetic.twist (shiftSite d (Magnetic.embed i.1))) i.2.2 i.2.2 : ℂ)

/-- The substitution of the gluino. -/
def csub (d : Fin 4 → ℤ) : Obs n →ₐ[ℂ] Obs n := subst (cslot d) (csgn d)

/-- **1.** The transition matrices are diagonal signs in the adjoint representation. -/
def TwistDiag : Prop := ∀ (n : ℕ) [NeZero n] (y : Site (2 * n)) (a b : Fin 3),
  (a ≠ b → adjColor (Magnetic.twist y) a b = 0) ∧ (adjColor (Magnetic.twist y) a a) ^ 2 = 1

/-- **2.** The cover of the moved configuration is the moved cover. -/
def LiftMove : Prop := ∀ (n : ℕ) [NeZero n] (d : Fin 4 → ℤ) (U : Config n) (l : Link (2 * n)),
  Magnetic.lift (cmove d U) l = Magnetic.lift U (shiftSite d l.1, l.2)

/-- **3.** The weight of the gluino is covariant. -/
def MajoranaMove : Prop := ∀ (n : ℕ) [NeZero n] (d : Fin 4 → ℤ) (U : Config n) (m : ℝ) (i j : Slot n),
  Magnetic.majorana U m (cslot d i) (cslot d j) = csgn d i * csgn d j * Magnetic.majorana (cmove d U) m i j

/-- **4.** The gauge weight is invariant. -/
def DensityMove : Prop := ∀ (n : ℕ) [NeZero n] (d : Fin 4 → ℤ) (β : ℝ) (U : Config n),
  Magnetic.gaugeDensity β (cmove d U) = Magnetic.gaugeDensity β U

/-- **5.** The product Haar measure is invariant. -/
def HaarMove : Prop := ∀ (n : ℕ) [NeZero n] (d : Fin 4 → ℤ) (F : Config n → ℂ),
  ∫ U, F (cmove d U) ∂linkMeasure n = ∫ U, F U ∂linkMeasure n

/-- **6.** The normalized expectation of P is invariant. From 1, 3, 4, 5 as `Move.expect_move`. -/
def ExpectMove : Prop := ∀ (n : ℕ) [NeZero n] (d : Fin 4 → ℤ) (β m : ℝ) (O : Config n → Obs n),
  Magnetic.expect β m (fun U => csub d (O (cmove d U))) = Magnetic.expect β m O

/-- **7.** Every polynomial at a moved site of the cover. -/
def PolyMove : Prop := ∀ (n : ℕ) [NeZero n] (d : Fin 4 → ℤ) (a : ℝ) (U : Config n) (y : Site (2 * n)) (P : Raw),
  Magnetic.polyAt a U (shiftSite d y) P = csub d (Magnetic.polyAt a (cmove d U) y P)

/-- **8.** A gauge invariant polynomial does not change under whole periods. -/
def PolyPeriod : Prop := ∀ (n : ℕ) [NeZero n] (q : Fin 4 → ℤ) (a : ℝ) (U : Config n) (y : Site (2 * n)) (P : Raw),
  (∀ u, turn u P = P) → Magnetic.polyAt a U (shiftSite (fun μ => n * q μ) y) P = Magnetic.polyAt a U y P

/-- **9.** One smeared field of P: translation by `d` sites and by `q` periods. The mean value in A does not change either. -/
def FieldMove : Prop := ∀ (P : Programme) (X : Auxiliary P) (i N : ℕ), 2 * X.d ≤ P.tr.side i → ∀ (V : Label) (f : Test) (d q : Fin 4 → ℤ),
  tsupport (f : E4 → ℂ) ⊆ cube X.d → tsupport (BoundsSplit.shiftT (meshVec (P.tr.a N) d + meshVec X.d q) f : E4 → ℂ) ⊆ cube X.d →
    ∀ U, X.field i N V (BoundsSplit.shiftT (meshVec (P.tr.a N) d + meshVec X.d q) f) U =
      csub (fun μ => d (μ + 1)) (X.field i N V f (cmove (fun μ => d (μ + 1)) U))

end Recon.Torus
