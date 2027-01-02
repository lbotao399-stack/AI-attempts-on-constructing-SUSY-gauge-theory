import ActualBufferedPinningCabin432
import YM.CF.Phase.Law
import Mathlib.Analysis.Complex.Exponential
/-! Literal terminal original cue-law scalar after carrying the
actual Pinning.cabin. Exact subtraction of the originally normalized
cue law. A uniform small cabin on actual law-positive support pays
the stated conditional bound; no claim this hypothesis is supplied
by the actual fitted counterterm. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Phase YM.CF.Buffered YM.Lattice Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 800000
variable {m B:Side}{c:Phase.Part m B}
def actualBufferedCabinCueScalar432(p:Pinning m B)(W:Scroll m B c)(U:Skin m B):ℂ:=
  ∫x:Cue m,(Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x)) ∂rains m
theorem actualBufferedOriginalCueLawComplexMass432(U:Skin m B):
    (∫x:Cue m,(Phase.law m B U x:ℂ) ∂rains m)=1:=by
  have h: (∫ x:Cue m,(Phase.law m B U x:ℂ) ∂rains m)=((∫ x:Cue m,Phase.law m B U x ∂rains m:ℝ):ℂ):=
    integral_ofReal (𝕜:=ℂ) (f:=Phase.law m B U)
  exact h.trans (by rw [rain_law];norm_num)
theorem actualBufferedCabinCueScalarBound432(p:Pinning m B)(W:Scroll m B c)(U:Skin m B)
    (ε:ℝ)(hε:0≤ε)(hε1:ε≤1)
    (hI:Integrable (fun x:Cue m=>(Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x))) (rains m))
    (hLaw:Integrable (Phase.law m B U) (rains m))
    (hSmall:∀x:Cue m,Phase.law m B U x≠0→‖p.cabin W (U,x)‖≤ε):
    ‖actualBufferedCabinCueScalar432 p W U-1‖≤2*ε:=by
  unfold actualBufferedCabinCueScalar432
  rw [←actualBufferedOriginalCueLawComplexMass432 U]
  have he: (∫ x:Cue m,(Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x)) ∂rains m)-
      (∫ x:Cue m,(Phase.law m B U x:ℂ) ∂rains m)=
      ∫ x:Cue m,(Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x))-(Phase.law m B U x:ℂ) ∂rains m:=
    (integral_sub hI hLaw.ofReal).symm
  change ‖(∫ x:Cue m,(Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x)) ∂rains m)-(∫ x:Cue m,(Phase.law m B U x:ℂ) ∂rains m)‖≤2*ε
  calc
    _=‖(∫ x:Cue m,((Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x))-(Phase.law m B U x:ℂ)) ∂rains m)‖:=congrArg norm he
    _≤2*ε:=by
      apply (norm_integral_le_integral_norm _).trans
      have hB:Integrable (fun x:Cue m=>(2*ε)*Phase.law m B U x) (rains m):=hLaw.const_mul _
      have hD:Integrable (fun x:Cue m=>(Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x))-(Phase.law m B U x:ℂ)) (rains m):=
        hI.sub hLaw.ofReal
      have hle:∀x:Cue m,‖(Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x))-(Phase.law m B U x:ℂ)‖≤(2*ε)*Phase.law m B U x:=by
        intro x
        by_cases h:Phase.law m B U x=0
        · simp [h]
        rw [show (Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x))-(Phase.law m B U x:ℂ)=
          (Phase.law m B U x:ℂ)*(Complex.exp (-p.cabin W (U,x))-1) by ring,
          norm_mul,Complex.norm_real,Real.norm_of_nonneg (law_positive m B U x)]
        have hE:=Complex.norm_exp_sub_one_le (x:= -p.cabin W (U,x)) (by
          rw [norm_neg];exact (hSmall x h).trans hε1)
        rw [norm_neg] at hE
        calc
          _≤Phase.law m B U x*(2*‖p.cabin W (U,x)‖):=mul_le_mul_of_nonneg_left hE (law_positive m B U x)
          _≤Phase.law m B U x*(2*ε):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSmall x h) (by norm_num)) (law_positive m B U x)
          _=_:=mul_comm _ _
      calc
        _≤∫x:Cue m,(2*ε)*Phase.law m B U x ∂rains m:=integral_mono hD.norm hB hle
        _=_:=by rw [integral_const_mul,rain_law,mul_one]
end
end Paper
#print axioms Paper.actualBufferedOriginalCueLawComplexMass432
#print axioms Paper.actualBufferedCabinCueScalarBound432
