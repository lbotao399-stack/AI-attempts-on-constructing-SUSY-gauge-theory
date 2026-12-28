import LocalBounds.SpinCone

/-!
# Two stabilizer shears on an actual null frame

The pole denotes a momentum covector. Its corresponding null test vector
has spatial sign reversed. The off-diagonal entry of the upper triangular
spin matrix is 1 for the first transverse vector and -i for the second.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action

def Compose.spinShear (z : ℂ) : SL2 :=
  ⟨!![1,z;0,1],by simp [det_fin_two]⟩

theorem Compose.spin_shear_val (z : ℂ) : (spinShear z : Mat2) = !![1,z;0,1] := rfl

theorem Compose.spin_shear_pole (z : ℂ) : spinShear z • pole = pole := by
  apply Subtype.ext
  change dualAction (spinTest (spinShear z)) pole.val = Spectral.split north
  rw [spin_column,spin_shear_val]
  simp [north]

theorem Compose.pauli_vector (a b c d : ℝ) :
    pauli ![a,b,c,d] = !![(a : ℂ)+d,(b : ℂ)-Complex.I*c;(b : ℂ)+Complex.I*c,(a : ℂ)-d] := rfl

def Compose.frameE : D2.V := ![1,0,0,-1]
def Compose.frameQ : D2.V := ![1/2,0,0,1/2]
def Compose.frameU (z : ℂ) : D2.V := ![0,z.re,-z.im,0]

theorem Compose.pauli_frame_e : pauli frameE = !![(0:ℂ),0;0,2] := by
  rw [frameE,pauli_vector]
  norm_num

theorem Compose.pauli_frame_q : pauli frameQ = !![(1:ℂ),0;0,0] := by
  rw [frameQ,pauli_vector]
  norm_num

theorem Compose.pauli_frame_u (z : ℂ) : pauli (frameU z) = !![0,z;conj z,0] := by
  rw [frameU,pauli_vector]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

theorem Compose.spin_shear_e (z : ℂ) : spinTest (spinShear z) frameE = frameE := by
  apply pauli_injective
  rw [pauli_test,pauli_frame_e,spin_shear_val]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [conjTranspose_apply,mul_apply,Fin.sum_univ_two]

theorem Compose.spin_shear_u (z : ℂ) (hz : conj z * z = 1) :
    spinTest (spinShear z) (frameU z) = frameU z + frameE := by
  apply pauli_injective
  rw [pauli_test,pauli_add,pauli_frame_e,pauli_frame_u,spin_shear_val]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjTranspose_apply,mul_apply,Fin.sum_univ_two,Complex.star_def,hz]

theorem Compose.spin_shear_q (z : ℂ) (hz : conj z * z = 1) :
    spinTest (spinShear z) frameQ = frameQ + frameU z + (1/2:ℝ) • frameE := by
  apply pauli_injective
  rw [pauli_test,pauli_add,pauli_add,pauli_smul,pauli_frame_q,pauli_frame_e,
    pauli_frame_u,spin_shear_val]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjTranspose_apply,mul_apply,Fin.sum_univ_two,Complex.star_def,hz,Complex.real_smul]

theorem Compose.pole_freq (v : D2.V) : nullFreq pole.val v = v 0 + v 3 := by
  change nullFreq (Spectral.split north) v = _
  rw [coordinates_freq]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change 1 * v 0 + (0 * v 1 + (0 * v 2 + (1 * v 3 + 0))) = _
  ring

theorem Compose.spin_span (v : D2.V) :
    v = ((v 0 - v 3)/2) • frameE + v 1 • frameU 1 + v 2 • frameU (-Complex.I) +
      nullFreq pole.val v • frameQ := by
  rw [pole_freq]
  funext i
  fin_cases i <;> simp [frameE,frameQ,frameU] <;> ring

def Compose.spinFrame : D2.NullFrame spinTest pole (nullFreq pole.val) where
  e := frameE
  x := frameU 1
  y := frameU (-Complex.I)
  q := frameQ
  span v := ⟨(v 0 - v 3)/2,v 1,v 2,spin_span v⟩
  shear u cases := by
    rcases cases with rfl|rfl
    · exact ⟨spinShear 1,spin_shear_pole _,spin_shear_e _,spin_shear_u _ (by simp),
        spin_shear_q _ (by simp)⟩
    · have norm : conj (-Complex.I) * (-Complex.I) = 1 := by simp
      exact ⟨spinShear (-Complex.I),spin_shear_pole _,spin_shear_e _,spin_shear_u _ norm,
        spin_shear_q _ norm⟩

theorem Compose.spin_frames (p : Light) : Nonempty (D2.NullFrame spinTest p (nullFreq p.val)) :=
  D2.frames_from_one (k := fun q : Light => nullFreq q.val) pole spin_transitive
    spin_test_mul (fun h => spin_dual h pole) spinFrame p

#print axioms XuGap.Compose.spin_shear_val
#print axioms XuGap.Compose.spin_shear_pole
#print axioms XuGap.Compose.pauli_vector
#print axioms XuGap.Compose.pauli_frame_e
#print axioms XuGap.Compose.pauli_frame_q
#print axioms XuGap.Compose.pauli_frame_u
#print axioms XuGap.Compose.spin_shear_e
#print axioms XuGap.Compose.spin_shear_u
#print axioms XuGap.Compose.spin_shear_q
#print axioms XuGap.Compose.pole_freq
#print axioms XuGap.Compose.spin_span
#print axioms XuGap.Compose.spin_frames
end XuGap
