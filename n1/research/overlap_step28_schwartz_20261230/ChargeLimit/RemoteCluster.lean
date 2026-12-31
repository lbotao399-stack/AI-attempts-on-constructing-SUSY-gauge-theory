import ChargeLimit.RemoteVector
import ChargeLimit.RemotePair

/-! The large imaginary-time diagonal tends to the squared
one-point reading of each vacuum. The spectral theorem for an
unbounded generator is not required. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform
namespace ChargeLimit.Ordered
open Physical Tubes GNS
variable {D : Data} {g : Test}

def singleWord (f : Test) : Word := [(.bilinear true,f)]

theorem WightmanData.remote_cluster (p : WightmanData D) (h : Before g) :
    Tendsto (remotePair D g) atTop (𝓝 (‖D.moment (singleWord h.boundaryTest)‖^2:ℂ)) := by
  let W := p.wightman p.energy
  let w := singleWord h.boundaryTest
  have her := p.numbers.ergodic
  rw [← p.number (kinBase (base W))] at her
  have ht := Realization.average_word (base W) her remote_total w
  rw [p.number] at ht
  have hu := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht.norm).pow 2
  rw [norm_smul,W.vacuum_unit,mul_one] at hu
  refine hu.congr fun n => ?_
  rw [p.remote_pair h,← p.number (kin W),pair_norm W,remote_vector W]
  rfl

theorem WightmanData.remote_real (p : WightmanData D) (h : Before g) :
    Tendsto (fun n => (remotePair D g n).re) atTop
      (𝓝 (‖D.moment (singleWord h.boundaryTest)‖^2)) := by
  have he := Complex.continuous_re.continuousAt.tendsto.comp (p.remote_cluster h)
  simpa only [Function.comp_def,← Complex.ofReal_pow,Complex.ofReal_re] using he

end ChargeLimit.Ordered
