import PhysicalSector.Insertions

/-! Only the degree-zero gluino jets occur in the plus insertion.
The doubled magnetic cover still uses the specified seam map. The
two subtracted numbers are computed on A, neither is a P mean. -/
noncomputable section
open MeasureTheory GoT LatticeGap LatticeGap.Xi LatticeDag.Energy LatticeDag.Xi
open XuGap.ActualFiniteSU2OverlapU01
namespace PhysicalSector

variable {n : ℕ} [NeZero n]

theorem expand_pair (v w : Obs n) (a b : ℂ) (β : ℝ) :
    integralP ((v - algebraMap ℂ _ a) * (w - algebraMap ℂ _ b)) β =
      integralP (v * w) β - b * integralP v β - a * integralP w β + a * b * zP n β := by
  have e : (v - algebraMap ℂ (Obs n) a) * (w - algebraMap ℂ (Obs n) b) =
      v * w - b • v - a • w + (a*b) • (1 : Obs n) := by
    rw [sub_mul, mul_sub, mul_sub, ← Algebra.commutes b v, ← Algebra.smul_def,
      ← Algebra.smul_def, ← map_mul, Algebra.smul_def (a * b), mul_one]
    abel
  rw [e]
  change insertionP n β _ = insertionP n β (v * w) - b * insertionP n β v -
    a * insertionP n β w + a * b * insertionP n β 1
  rw [map_add, map_sub, map_sub, map_smul, map_smul, map_smul]
  rfl

theorem large_independent (a : ℝ) (x : Site n) (U V : Config n) :
    LatticeGap.polyAt a U x plusRaw = LatticeGap.polyAt a V x plusRaw := by
  rw [plus_simple, plus_simple]
  simp only [LatticeGap.polyAt, FreeAlgebra.lift_ι_apply, factorAt, spinDiffs, List.foldr_nil]

theorem magnetic_independent (a : ℝ) (y : Site (2 * n)) (U V : Config n) :
    Magnetic.polyAt a U y plusRaw = Magnetic.polyAt a V y plusRaw := by
  rw [plus_simple, plus_simple]
  simp only [Magnetic.polyAt, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply,
    Magnetic.coverFactor, Magnetic.coverDiffs, List.foldr_nil]

variable {P : Programme}

def rawP (X : Auxiliary P) (i N : ℕ) (f : Test) : Obs (X.size N) :=
  (X.Z i N : ℂ) • ∑ y, (P.tr.a N ^ 4 : ℂ) • f (X.pos N y) •
    Magnetic.polyAt (P.tr.a N) (1 : Config (X.size N)) y plusRaw

theorem rawA_fixed (X : Auxiliary P) (i N : ℕ) (f : Test) (U : Config (P.tr.size i N)) :
    plusSmear X i N f U = plusSmear X i N f 1 := by
  unfold plusSmear
  simp_rw [fun x => large_independent (P.tr.a N) x U 1]

theorem plus_centered (X : Auxiliary P) (i N : ℕ) (f : Test) (U : Config (X.size N)) :
    X.plus i N f U = rawP X i N f - algebraMap ℂ _
      (integralA (plusSmear X i N f 1) (P.tr.β i N) / zA (P.tr.size i N) (P.tr.β i N)) := by
  unfold Auxiliary.plus rawP LatticeGap.expect
  rw [integralA_real, zA_real]
  simp_rw [fun y => magnetic_independent (P.tr.a N) y U 1]
  have A : plusSmear X i N f = fun _ => plusSmear X i N f 1 :=
    funext (rawA_fixed X i N f)
  have hw := congrArg (fun O : Config (P.tr.size i N) → Obs (P.tr.size i N) =>
    ∫ V, (gaugeDensity (P.tr.β i N) V : ℂ) * LatticeGap.berezin V 0 (O V) ∂linkMeasure (P.tr.size i N)) A
  dsimp only at hw
  rw [hw]

theorem pair_expansion (X : Auxiliary P) (i N : ℕ) :
    let β : ℂ := P.tr.β i N
    let a := integralA (plusSmear X i N X.f 1) β / zA (P.tr.size i N) β
    let b := integralA (plusSmear X i N X.g 1) β / zA (P.tr.size i N) β
    let v := rawP X i N X.f
    let w := rawP X i N X.g
    pairInt X i N = integralP (v * w) β - b * integralP v β - a * integralP w β +
      a * b * zP (X.size N) β := by
  intro β a b v w
  rw [show pairInt X i N = integralP ((v - algebraMap ℂ _ a) * (w - algebraMap ℂ _ b)) (P.tr.β i N) by
    rw [integralP_real]
    unfold pairInt
    simp only [plus_centered]
    rfl]
  exact expand_pair v w a b (P.tr.β i N)

#print axioms PhysicalSector.expand_pair
#print axioms PhysicalSector.large_independent
#print axioms PhysicalSector.magnetic_independent
#print axioms PhysicalSector.rawP
#print axioms PhysicalSector.rawA_fixed
#print axioms PhysicalSector.plus_centered
#print axioms PhysicalSector.pair_expansion
end PhysicalSector
