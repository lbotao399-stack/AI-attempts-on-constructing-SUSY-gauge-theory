import XuGap.NativeMagneticColorPerturbL2947
import XuGap.MagneticPhysicalScalarSlices947
import XuGap.MagneticNeutralRectangle947
namespace XuGap.NativeMagneticPhysicalPerturb947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Matrix BigOperators
open XuGap.MagneticSpin947 XuGap.MagneticCoverDescent947 XuGap.MagneticMeasureBounds947
open XuGap.MagneticGroundCover947 XuGap.MagneticPhysicalScalarSlices947 XuGap.MagneticPhysicalSeam947
open XuGap.NativeMagneticColorL2947 XuGap.NativeMagneticColorPerturbL2947 XuGap.NativeMagneticNeutralLift947
open XuGap.NativeMagneticPerturbBound947 XuGap.MagneticGammaHermitian947 XuGap.MagneticNeutralRectangle947

theorem phiHaar_continuous: Continuous phiHaar:=by
  let f:=positiveGroundCover 1 2 (by norm_num) (by norm_num) (0,0)
  have he:phiHaar=scalar f 0:=by
    funext z
    unfold phiHaar scalar f
    rw [positiveGroundCover_descend]
    rfl
  rw [he]
  exact scalar_continuous f 0 (positiveGroundCover_contDiff_two 1 2 (by norm_num) (by norm_num) (0,0)).continuous
    (fun x=>by simpa [f,phase] using positiveGroundCover_seam 1 2 (by norm_num) (by norm_num) (0,0) 1 x)
    (fun x=>by simpa [f,phase] using positiveGroundCover_seam 1 2 (by norm_num) (by norm_num) (0,0) 3 x)

theorem phiHaar_bound: ∃ C:ℝ,0≤C ∧ ∀ z,‖phiHaar z‖≤C:=by
  let f:=positiveGroundCover 1 2 (by norm_num) (by norm_num) (0,0)
  have he:phiHaar=scalar f 0:=by
    funext z
    unfold phiHaar scalar f
    rw [positiveGroundCover_descend]
    rfl
  rw [he]
  exact physical_scalar_bound 1 2 f 0 (positiveGroundCover_contDiff_two 1 2 (by norm_num) (by norm_num) (0,0)).continuous
    (positiveGroundCover_seam 1 2 (by norm_num) (by norm_num) (0,0))

theorem perturb_rows_mem (p n z:HaarRect→Spin) (hp:Continuous p) (hn:Continuous n) (hz:Continuous z):
    MemLp (fun x=>chargedVariationPlus (phiHaar x) (z x)) 2 mu ∧
    MemLp (fun x=>chargedVariationMinus (phiHaar x) (z x)) 2 mu ∧
    MemLp (fun x=>neutralVariation (phiHaar x) (p x) (n x)) 2 mu :=by
  have hφ:Continuous (fun x:HaarRect=>phiHaar x):=phiHaar_continuous
  have hg:Continuous (gamma 0):=(gammaCLM 0).continuous
  have hgp:Continuous (fun x=>gamma 0 (p x)):=hg.comp hp
  have hgn:Continuous (fun x=>gamma 0 (n x)):=hg.comp hn
  have hgz:Continuous (fun x=>gamma 0 (z x)):=hg.comp hz
  constructor
  · apply continuous_product_memLp
    unfold chargedVariationPlus
    fun_prop
  · constructor <;> apply continuous_product_memLp
    · unfold chargedVariationMinus
      fun_prop
    · unfold neutralVariation
      fun_prop

theorem neutral_low_norm_sq (a b:ℂ):
    let z:HaarRect→Spin:=fun _=>neutralMinusSpin a b
    let hz:MemLp z 2 mu:=continuous_product_memLp _ _ continuous_const
    ‖colorRow 0 0 (rowOf z hz)‖^2=2*(‖a‖^2+‖b‖^2):=by
  dsimp only
  letI:=rectangle_probability
  rw [colorRow_norm_sq]
  simp only [norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_add,rowOf,rowL2_norm_sq]
  rw [integral_const]
  simp [PiLp.norm_sq_eq_of_L2,neutralMinusSpin,Fin.sum_univ_four]

theorem low_reader_norm_sq (a b:ℂ)
    (hp:MemLp (fun x=>perturbPlus (phiHaar x) a b) 2 mu)
    (hn:MemLp (fun x=>perturbMinus (phiHaar x) a b) 2 mu):
    ‖actualReadCLM (colorRow (rowOf _ hp) (rowOf _ hn) 0)‖^2=4*(‖a‖^2+‖b‖^2):=by
  rw [read_low_perturb,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  change ‖2*Complex.I*b‖^2+‖2*Complex.I*a‖^2=_
  simp only [norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one]
  ring
end
end XuGap.NativeMagneticPhysicalPerturb947
#print axioms XuGap.NativeMagneticPhysicalPerturb947.phiHaar_continuous
#print axioms XuGap.NativeMagneticPhysicalPerturb947.phiHaar_bound
#print axioms XuGap.NativeMagneticPhysicalPerturb947.perturb_rows_mem
#print axioms XuGap.NativeMagneticPhysicalPerturb947.neutral_low_norm_sq
#print axioms XuGap.NativeMagneticPhysicalPerturb947.low_reader_norm_sq
