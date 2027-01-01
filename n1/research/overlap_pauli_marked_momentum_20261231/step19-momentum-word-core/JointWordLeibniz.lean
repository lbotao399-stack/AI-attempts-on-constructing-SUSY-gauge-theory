import CompactWordMomentum
/-! For the literal joint tensor used by the source Gram: simultaneous
coordinate differentiation satisfies its finite insertion sum and
product Leibniz rule, including zero-length factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped SchwartzMap Topology
open Step18.Canonical
namespace Step19Prep.WordMomentum

theorem directionTest_path_derivative {k : ℕ} (d : Paper.Space) (f : JointTest k)
    (x : Configuration k) :
    HasDerivAt (fun t : ℝ=>f (x+t • totalDirection k d)) (directionTest d f x) 0 := by
  have hp := (hasDerivAt_const (0:ℝ) x).add
    ((hasDerivAt_id (0:ℝ)).smul_const (totalDirection k d))
  change HasDerivAt (fun t : ℝ=>x+id t • totalDirection k d)
    (0+(1:ℝ) • totalDirection k d) (0:ℝ) at hp
  have h : HasDerivAt (fun t:ℝ=>x+t • totalDirection k d) (totalDirection k d) 0 := by
    simpa only [id_eq,one_smul,zero_add] using hp
  have h' := (f.hasFDerivAt (x+0 • totalDirection k d)).comp_hasDerivAt 0 h
  simpa only [zero_smul,add_zero,Function.comp_def,directionTest_fderiv] using h'

theorem directionTest_tensor {k l : ℕ} (P : JointTensor) (d : Paper.Space)
    (f : JointTest k) (g : JointTest l) :
    directionTest d (P.tensor f g)=P.tensor (directionTest d f) g+P.tensor f (directionTest d g) := by
  ext x
  let y : Configuration k := fun j=>x (Fin.castAdd l j)
  let z : Configuration l := fun j=>x (Fin.natAdd k j)
  have hl := directionTest_path_derivative d (P.tensor f g) x
  have hf := directionTest_path_derivative d f y
  have hg := directionTest_path_derivative d g z
  have he : (fun t:ℝ=>P.tensor f g (x+t • totalDirection (k+l) d)) =
    (fun t:ℝ=>f (y+t • totalDirection k d)*g (z+t • totalDirection l d)) := by
    funext t
    rw [P.tensor_apply]
    rfl
  rw [he] at hl
  have hr := hf.mul hg
  have hEq := hl.deriv.symm.trans hr.deriv
  simpa only [zero_smul,add_zero,add_apply,P.tensor_apply,y,z] using hEq

end Step19Prep.WordMomentum
