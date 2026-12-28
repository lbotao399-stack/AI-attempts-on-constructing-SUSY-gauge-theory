import XuGap.FilterActions

/-!
# Change of spatial axes at fixed time on the two arguments of a boost

Frequencies transform by the inverse isometry. The new axes undo that
change in the second phase. The unit energy frame is unchanged.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {Ω : H} {E s t : ℝ}
    {P : ℝ → H →L[ℂ] H} {j K : ℝ}
    {A : ℝ → Momentum → H →L[ℂ] H} {B : Momentum → H →L[ℂ] H}
    (J : Momentum ≃ₗᵢ[ℝ] Momentum) (ht : ∀ k, J k 0 = k 0)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def FiniteWaves.reframe (a : FiniteWaves Momentum Y) : FiniteWaves Momentum Y :=
  ⟨a.size,fun n i => J.symm (a.freq n i),a.coeff⟩

theorem offsetPhase_reframe (k x : Momentum) :
    offsetPhase (J.symm k) x = offsetPhase k (J x) := by
  have h := J.inner_map_map x (J.symm k)
  rw [J.apply_symm_apply] at h
  rw [offsetPhase,offsetPhase,h]

theorem FiniteWaves.eval_reframe (a : FiniteWaves Momentum Y)
    (R : Momentum ≃ₗᵢ[ℝ] Momentum) (n : ℕ) (x : Momentum) (y : Spatial) :
    (a.reframe J).eval n (fun k =>
      offsetPhase k x * spatialPhase (boostSpace E ((J.trans R) k)) y) =
    a.eval n (fun k => offsetPhase k (J x) * spatialPhase (boostSpace E (R k)) y) := by
  simp only [FiniteWaves.eval,FiniteWaves.reframe,offsetPhase_reframe,
    LinearIsometryEquiv.trans_apply,J.apply_symm_apply]

def BoostOrbit.reframe {D : Momentum → Spatial → Y} (a : BoostOrbit E D)
    (ht : ∀ k, J k 0 = k 0) : BoostOrbit E (fun x => D (J x)) where
  axes := J.trans a.axes
  time k := (a.time (J k)).trans (ht k)
  waves := a.waves.reframe J
  bound := a.bound
  bounded n x y := by rw [FiniteWaves.eval_reframe]; exact a.bounded _ _ _
  limit x y := by simp_rw [FiniteWaves.eval_reframe]; exact a.limit _ _

def OddBoost.reframe (a : OddBoost E j K B) (ht : ∀ k, J k 0 = k 0) :
    OddBoost E j K (fun x => B (J x)) where
  frame := a.frame
  push x := a.push (J x)
  contract x := a.contract (J x)
  mixed x := a.mixed (J x)
  base x := a.base (J x)
  orbit := a.orbit.reframe J ht
  cov x := a.cov (J x)

def TimelikeOdd.reframe (a : TimelikeOdd P Ω j A) :
    TimelikeOdd P Ω j (fun e x => A e (J x)) where
  frame := a.frame
  boost := a.boost
  cov e he hu := by rw [map_zero]; exact a.cov e he hu
  U x := a.U (J x)
  move e he hu x := by rw [map_zero]; exact a.move e he hu _

theorem RegularBand.reframe (a : RegularBand B) :
    RegularBand (fun x => B (J x)) :=
  ⟨a.cont.comp J.continuous,a.bdd.imp fun _ h x => h (J x)⟩

def OddShellFamily.reframe (a : OddShellFamily P Ω j K A) (ht : ∀ k, J k 0 = k 0) :
    OddShellFamily P Ω j K (fun e x => A e (J x)) where
  regular e h k := (a.regular e h k).reframe J
  frame e h k := (a.frame e h k).reframe J ht
  interior := a.interior.reframe J

#print axioms XuGap.offsetPhase_reframe
#print axioms XuGap.FiniteWaves.eval_reframe
#print axioms XuGap.RegularBand.reframe

end XuGap
