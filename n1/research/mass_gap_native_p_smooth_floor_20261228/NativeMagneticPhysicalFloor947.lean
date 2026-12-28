import XuGap.NativeMagneticPhysicalRows947
import XuGap.NativeMagneticPhysicalPerturb947
import XuGap.NativeMagneticOppositeFloor947
namespace XuGap.NativeMagneticPhysicalFloor947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Matrix BigOperators
open XuGap.MagneticSpin947 XuGap.MagneticCoverDescent947 XuGap.MagneticMeasureBounds947
open XuGap.MagneticNegativeFlux947 XuGap.MagneticPhysicalSeam947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticNeutralPhysicalSlot947 XuGap.MagneticNeutralPhysicalFloor947
open XuGap.NativeMagneticColorL2947 XuGap.NativeMagneticColorPerturbL2947
open XuGap.NativeMagneticPhysicalRows947 XuGap.NativeMagneticPhysicalPerturb947
open XuGap.NativeMagneticUnperturbedOpposite947 XuGap.NativeMagneticNeutralLift947
open XuGap.NativeMagneticPerturbBound947 XuGap.NativeMagneticOppositeFloor947

structure SmoothOpposite where
  p:MagCoord→Spin
  n:MagCoord→Spin
  z:MagCoord→Spin
  hp:ContDiff ℝ 2 p
  hn:ContDiff ℝ 2 n
  hz:ContDiff ℝ 2 z
  hsp:∀ i x,p (x+e i)=phase 1 2 i x • p x
  hsn:∀ i x,n (x+e i)=negativePhase 1 2 i x • n x
  hsz:∀ i x,z (x+e i)=z x
  hop:Opposite p
  hon:Opposite n
  hoz:Opposite z

namespace SmoothOpposite
def pRow (u:SmoothOpposite):HaarRect→Spin := descend u.p
def nRow (u:SmoothOpposite):HaarRect→Spin := descend u.n
def zRow (u:SmoothOpposite):HaarRect→Spin := descend u.z
def zLow (u:SmoothOpposite):Spin := neutralMinusSpin (neutralMean u.z 1) (neutralMean u.z 2)
def zHigh (u:SmoothOpposite):HaarRect→Spin := fun x=>u.zRow x-u.zLow

theorem pRow_cont (u:SmoothOpposite):Continuous u.pRow:=
  descend_continuous _ u.hp.continuous (fun x=>by simpa [phase] using u.hsp 1 x) (fun x=>by simpa [phase] using u.hsp 3 x)
theorem nRow_cont (u:SmoothOpposite):Continuous u.nRow:=
  descend_continuous _ u.hn.continuous (fun x=>by simpa [negativePhase,phase] using u.hsn 1 x)
    (fun x=>by simpa [negativePhase,phase] using u.hsn 3 x)
theorem zRow_cont (u:SmoothOpposite):Continuous u.zRow:=
  descend_continuous _ u.hz.continuous (u.hsz 1) (u.hsz 3)
theorem zHigh_cont (u:SmoothOpposite):Continuous u.zHigh:=u.zRow_cont.sub continuous_const

def original (u:SmoothOpposite):ColorL2:=colorsOf u.pRow u.nRow u.zRow
  (continuous_product_memLp _ _ u.pRow_cont) (continuous_product_memLp _ _ u.nRow_cont)
  (continuous_product_memLp _ _ u.zRow_cont)
def high (u:SmoothOpposite):ColorL2:=colorsOf u.pRow u.nRow u.zHigh
  (continuous_product_memLp _ _ u.pRow_cont) (continuous_product_memLp _ _ u.nRow_cont)
  (continuous_product_memLp _ _ u.zHigh_cont)
def low (u:SmoothOpposite):ColorL2:=colorRow 0 0 (rowOf (fun _=>u.zLow) (continuous_product_memLp _ _ continuous_const))

theorem split (u:SmoothOpposite):u.original=u.low+u.high:=by
  apply PiLp.ext
  intro i
  fin_cases i
  · change rowOf u.pRow (continuous_product_memLp _ _ u.pRow_cont)=0+rowOf u.pRow (continuous_product_memLp _ _ u.pRow_cont)
    simp
  · change rowOf u.nRow (continuous_product_memLp _ _ u.nRow_cont)=0+rowOf u.nRow (continuous_product_memLp _ _ u.nRow_cont)
    simp
  · change ((Real.sqrt 2:ℝ):ℂ) • rowOf u.zRow (continuous_product_memLp _ _ u.zRow_cont) =
      ((Real.sqrt 2:ℝ):ℂ) • rowOf (fun _=>u.zLow) (continuous_product_memLp _ _ continuous_const)+((Real.sqrt 2:ℝ):ℂ) • rowOf u.zHigh (continuous_product_memLp _ _ u.zHigh_cont)
    rw [←smul_add]
    congr 1
    unfold rowOf
    rw [←MemLp.toLp_add]
    apply (MemLp.toLp_eq_toLp_iff _ _).mpr
    filter_upwards [] with x
    change u.zRow x=u.zLow+(u.zRow x-u.zLow)
    abel

def dP (u:SmoothOpposite):HaarRect→Spin:=fun x=>descend (D 1 2 0 1 u.p) x+descend (D 1 2 2 3 u.p) x
def dN (u:SmoothOpposite):HaarRect→Spin:=fun x=>descend (negativeD 1 2 0 1 u.n) x+descend (negativeD 1 2 2 3 u.n) x
def dZ (u:SmoothOpposite):HaarRect→Spin:=fun x=>descend (D 0 0 0 1 u.z) x+descend (D 0 0 2 3 u.z) x
theorem dP_mem (u:SmoothOpposite):MemLp u.dP 2 mu:=by
  exact (row_D_mem 1 2 0 1 u.p u.hp (fun x=>by simpa [phase] using u.hsp 1 x) (fun x=>by simpa [phase] using u.hsp 3 x)).add
    (row_D_mem 1 2 2 3 u.p u.hp (fun x=>by simpa [phase] using u.hsp 1 x) (fun x=>by simpa [phase] using u.hsp 3 x))
theorem dN_mem (u:SmoothOpposite):MemLp u.dN 2 mu:=by
  exact (row_negativeD_mem 1 2 0 1 u.n u.hn (fun x=>by simpa [negativePhase,phase] using u.hsn 1 x) (fun x=>by simpa [negativePhase,phase] using u.hsn 3 x)).add
    (row_negativeD_mem 1 2 2 3 u.n u.hn (fun x=>by simpa [negativePhase,phase] using u.hsn 1 x) (fun x=>by simpa [negativePhase,phase] using u.hsn 3 x))
theorem dZ_mem (u:SmoothOpposite):MemLp u.dZ 2 mu:=
  (row_D_mem 0 0 0 1 u.z u.hz (u.hsz 1) (u.hsz 3)).add (row_D_mem 0 0 2 3 u.z u.hz (u.hsz 1) (u.hsz 3))

def d0 (u:SmoothOpposite):ColorL2:=colorsOf u.dP u.dN u.dZ u.dP_mem u.dN_mem u.dZ_mem

theorem complement_floor (u:SmoothOpposite): Real.sqrt (4*Real.pi)*‖u.high‖≤‖u.d0‖:=by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),high,d0,colorsOf_norm_sq,colorsOf_norm_sq]
  have h:=unperturbed_opposite_floor u.p u.n u.z u.hp u.hn u.hz u.hsp u.hsn u.hsz u.hop u.hon u.hoz
  unfold physicalMass chargedEnergy negativeEnergy at h
  unfold colorMass
  -- expand the integrals in exactly their original physical row norms
  have hP:Integrable (fun x=>‖u.pRow x‖^2) mu:=(continuous_product_memLp 2 _ u.pRow_cont).integrable_norm_pow (by norm_num)
  have hN:Integrable (fun x=>‖u.nRow x‖^2) mu:=(continuous_product_memLp 2 _ u.nRow_cont).integrable_norm_pow (by norm_num)
  have hZ:Integrable (fun x=>‖u.zHigh x‖^2) mu:=(continuous_product_memLp 2 _ u.zHigh_cont).integrable_norm_pow (by norm_num)
  have hDP:=u.dP_mem.integrable_norm_pow (by norm_num)
  have hDN:=u.dN_mem.integrable_norm_pow (by norm_num)
  have hDZ:=u.dZ_mem.integrable_norm_pow (by norm_num)
  have h1:=integral_add (hP.add hN) (hZ.const_mul 2)
  have h2:=integral_add hP hN
  simp only [Pi.add_apply] at h1
  rw [h2,integral_const_mul] at h1
  have h3:=integral_add (hDP.add hDN) (hDZ.const_mul 2)
  have h4:=integral_add hDP hDN
  simp only [Pi.add_apply] at h3
  rw [h4,integral_const_mul] at h3
  rw [h1,h3]
  exact h

theorem d0_reader_zero (u:SmoothOpposite): actualReadCLM u.d0=0:=by
  rw [actualReadCLM_apply]
  apply PiLp.ext
  intro i
  fin_cases i
  · change ⟪groundPlusL2,rowOf u.dP u.dP_mem⟫_ℂ=0
    have h1:=row_D_mem 1 2 0 1 u.p u.hp (fun x=>by simpa [phase] using u.hsp 1 x) (fun x=>by simpa [phase] using u.hsp 3 x)
    have h2:=row_D_mem 1 2 2 3 u.p u.hp (fun x=>by simpa [phase] using u.hsp 1 x) (fun x=>by simpa [phase] using u.hsp 3 x)
    change ⟪groundPlusL2,(h1.add h2).toLp (_+_)⟫_ℂ=0
    rw [MemLp.toLp_add,inner_add_right]
    change ⟪groundPlusL2,rowOf _ h1⟫_ℂ+⟪groundPlusL2,rowOf _ h2⟫_ℂ=0
    rw [read_Dplus_zero u.p u.hp u.hsp 0 1 (Or.inl ⟨rfl,rfl⟩) h1,
      read_Dplus_zero u.p u.hp u.hsp 2 3 (Or.inr ⟨rfl,rfl⟩) h2,zero_add]
  · change ⟪groundMinusL2,rowOf u.dN u.dN_mem⟫_ℂ=0
    have h1:=row_negativeD_mem 1 2 0 1 u.n u.hn (fun x=>by simpa [negativePhase,phase] using u.hsn 1 x) (fun x=>by simpa [negativePhase,phase] using u.hsn 3 x)
    have h2:=row_negativeD_mem 1 2 2 3 u.n u.hn (fun x=>by simpa [negativePhase,phase] using u.hsn 1 x) (fun x=>by simpa [negativePhase,phase] using u.hsn 3 x)
    change ⟪groundMinusL2,(h1.add h2).toLp (_+_)⟫_ℂ=0
    rw [MemLp.toLp_add,inner_add_right]
    change ⟪groundMinusL2,rowOf _ h1⟫_ℂ+⟪groundMinusL2,rowOf _ h2⟫_ℂ=0
    rw [read_Dminus_zero u.n u.hn u.hsn 0 1 (Or.inl ⟨rfl,rfl⟩) h1,
      read_Dminus_zero u.n u.hn u.hsn 2 3 (Or.inr ⟨rfl,rfl⟩) h2,zero_add]

end SmoothOpposite
end
end XuGap.NativeMagneticPhysicalFloor947
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.pRow_cont
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.nRow_cont
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.zRow_cont
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.zHigh_cont
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.split
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.dP_mem
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.dN_mem
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.dZ_mem
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.complement_floor
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.d0_reader_zero
