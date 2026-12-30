import Sector

/-! A simultaneous change of the fine links and binary face representative.
The paths, observables and gauge law are those of the four-cut model.
Only an explicit link coboundary relates the two face tables here. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

abbrev Signs (N : Side) := Edge (Site N) → Bool

def linkSign (a : Bool) : E := if a then central else 1

theorem central_square : central * central = 1 := by
  apply group.mat_injective
  change fund (central * central) = fund 1
  rw [fund_mul,fund_central,neg_mul_neg,one_mul,fund_one]

theorem sign_xor (a b : Bool) : linkSign (a ^^ b) = linkSign a * linkSign b := by
  cases a <;> cases b <;> simp [linkSign,central_square]

theorem sign_inverse (a : Bool) : (linkSign a)⁻¹ = linkSign a := by
  apply inv_eq_of_mul_eq_one_right
  rw [← sign_xor,Bool.xor_self]
  rfl

theorem sign_commutes (a : Bool) (g : E) : Commute (linkSign a) g := by
  change linkSign a * g = g * linkSign a
  apply group.mat_injective
  change fund (linkSign a * g) = fund (g * linkSign a)
  cases a <;> simp [linkSign,fund_mul,fund_central]

theorem flip_entry (U : Bkg N) (z : Signs N) (a : Edge (Site N)) :
    flipLinks U z a = linkSign (z a) * U a := by
  unfold flipLinks linkSign
  split <;> simp

theorem flip_twice (U : Bkg N) (z : Signs N) : flipLinks (flipLinks U z) z = U := by
  funext a
  rw [flip_entry,flip_entry,← mul_assoc,← sign_xor,Bool.xor_self]
  exact one_mul _

theorem step_flip (U : Bkg N) (z : Signs N) (x : Site N) (d : Step) :
    d.read (flipLinks U z) x = linkSign (z (d.used x)) * d.read U x := by
  unfold Step.read
  split
  · rw [flip_entry,mul_inv_rev,sign_inverse,(sign_commutes _ _).eq]
  · exact flip_entry U z _

/-- Negative steps use the sign on the corresponding positive bond. -/
def pathParity (z : Signs N) (x : Site N) : Walk → Bool
  | [] => false
  | d :: w => z (d.used x) ^^ pathParity z (x + d.vec) w

theorem travel_flip (U : Bkg N) (z : Signs N) (x : Site N) (w : Walk) :
    travel (flipLinks U z) x w = linkSign (pathParity z x w) * travel U x w := by
  induction w generalizing x with
  | nil => exact (one_mul _).symm
  | cons d w ih =>
    rw [pathParity,sign_xor,travel,travel,step_flip,ih]
    exact (sign_commutes _ _).symm.mul_mul_mul_comm _ _

def coboundary (z : Signs N) : Faces N := fun x i j =>
  (z (x,i) ^^ z (x + step i,j)) ^^ (z (x,j) ^^ z (x + step j,i))

def changeFaces (b : Faces N) (z : Signs N) : Faces N :=
  fun x i j => b x i j ^^ coboundary z x i j

theorem square_parity (z : Signs N) (x : Site N) (i j : Axis) :
    pathParity z x (square i j) = coboundary z x i j := by
  have h : x + step i + step j + -step i = x + step j := by abel
  have k : x + step i + step j - step i = x + step j := by abel
  simp only [square,pathParity,Step.vec_pos,Step.vec_neg,h]
  simp only [Step.used,posDir,negDir,Bool.false_eq_true,if_false,if_true,k,
    add_sub_cancel_right,Bool.xor_false,coboundary,Bool.xor_assoc]
  rw [Bool.xor_comm (z (x + step j,i))]

theorem change_symmetric (b : Faces N) (sym : SymmetricFaces b) (z : Signs N) :
    SymmetricFaces (changeFaces b z) := by
  intro x i j
  unfold changeFaces coboundary
  rw [sym x i j,Bool.xor_comm (z (x,i) ^^ z (x + step i,j))]

theorem change_twice (b : Faces N) (z : Signs N) : changeFaces (changeFaces b z) z = b := by
  funext x i j
  rw [changeFaces,changeFaces,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem corrected_sign_form (b : Faces N) (U : Bkg N) (x : Site N) (i j : Axis) :
    corrected b U x i j = linkSign (b x i j) * travel U x (square i j) := by
  unfold corrected linkSign
  split <;> simp

theorem change_corrected (b : Faces N) (z : Signs N) (U : Bkg N) (x : Site N) (i j : Axis) :
    corrected (changeFaces b z) (flipLinks U z) x i j = corrected b U x i j := by
  rw [corrected_sign_form,corrected_sign_form,travel_flip,square_parity,
    ← mul_assoc,← sign_xor,changeFaces,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem change_density (β : ℝ) (b : Faces N) (z : Signs N) (U : Bkg N) :
    gaugeDensity β (changeFaces b z) (flipLinks U z) = gaugeDensity β b U := by
  simp only [gaugeDensity,change_corrected]

def signLinks (z : Signs N) : Bkg N := fun a => linkSign (z a)

theorem flip_eq_mul (z : Signs N) :
    (fun U : Bkg N => flipLinks U z) = (fun U => signLinks z * U) := by
  funext U a
  exact flip_entry U z a

theorem flip_continuous (z : Signs N) : Continuous (fun U : Bkg N => flipLinks U z) := by
  rw [flip_eq_mul]
  exact continuous_const.mul continuous_id

theorem flip_haar (z : Signs N) :
    MeasurePreserving (fun U : Bkg N => flipLinks U z) (linkHaar N) (linkHaar N) := by
  rw [flip_eq_mul]
  unfold linkHaar
  exact measurePreserving_mul_left _ _

theorem flip_embedding (z : Signs N) : MeasurableEmbedding (fun U : Bkg N => flipLinks U z) := by
  rw [flip_eq_mul]
  exact (MeasurableEquiv.mulLeft (signLinks z)).measurableEmbedding

theorem flip_support (β : ℝ) (b : Faces N) (z : Signs N) :
    Set.MapsTo (fun U => flipLinks U z) (tsupport (gaugeDensity β b))
      (tsupport (gaugeDensity β (changeFaces b z))) := by
  apply Set.MapsTo.closure _ (flip_continuous z)
  intro U h
  exact Function.mem_support.mpr (by rw [change_density]; exact Function.mem_support.mp h)

theorem change_support (β : ℝ) (b : Faces N) (z : Signs N) (U : Bkg N) :
    flipLinks U z ∈ tsupport (gaugeDensity β (changeFaces b z)) ↔
      U ∈ tsupport (gaugeDensity β b) := by
  refine ⟨fun h => ?_,fun h => flip_support β b z h⟩
  have t : flipLinks (flipLinks U z) z ∈
      tsupport (gaugeDensity β (changeFaces (changeFaces b z) z)) :=
    flip_support β (changeFaces b z) z h
  rwa [flip_twice,change_twice] at t

/-- The pulled-back observable need only agree on the original support.
An arbitrary spectator must be evaluated on the transformed links. -/
theorem change_weighted (β : ℝ) (b : Faces N) (z : Signs N) (f g : Bkg N → ℂ)
    (hf : Integrable (weighted β (changeFaces b z) f) (linkHaar N))
    (matchOn : ∀ U ∈ tsupport (gaugeDensity β b), f (flipLinks U z) = g U) :
    sameIntegral N (weighted β (changeFaces b z) f) (weighted β b g) := by
  have eq : (weighted β (changeFaces b z) f) ∘ (fun U => flipLinks U z) = weighted β b g := by
    funext U
    rw [Function.comp_apply,weighted,weighted,change_density]
    by_cases hz : gaugeDensity β b U = 0
    · simp [hz]
    rw [matchOn U (subset_closure (Function.mem_support.mpr hz))]
  rw [← eq]
  exact ⟨hf,(flip_haar z).integrable_comp_of_integrable hf,
    ((flip_haar z).integral_comp (flip_embedding z) _).symm⟩

theorem change_spectator (β : ℝ) (b : Faces N) (z : Signs N) (f : Bkg N → ℂ)
    (hc : ContinuousOn f (tsupport (gaugeDensity β (changeFaces b z)))) :
    sameIntegral N (weighted β (changeFaces b z) f)
      (weighted β b (fun U => f (flipLinks U z))) :=
  change_weighted β b z f _ (weighted_integrable _ _ _ hc) (fun _ _ => rfl)

theorem change_overlap (U : Bkg N) (h : PlaqBound matter U (1/60)) (z : Signs N) :
    (rotated axes (flipLinks U z)).overlap = (rotated axes U).overlap := by
  rw [← rotate_D axes _ ((center_cap U z _).mpr h),center_operator,rotate_D axes U h]

theorem change_kernel (U : Bkg N) (h : PlaqBound matter U (1/60)) (z : Signs N) (a : ℂ) :
    kernelDim (flipLinks U z) a = kernelDim U a := by
  rw [kernelDim,kernelDim,change_overlap U h z]

theorem change_trace_residue (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (z : Signs N) (k : ℕ) : traceResidue e (flipLinks U z) k ↔ traceResidue e U k := by
  unfold traceResidue dir
  rw [change_overlap U h z]
  rfl

theorem change_real_mass (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (z : Signs N) (m : ℂ) : realMass e axes (flipLinks U z) m = realMass e axes U m := by
  rw [realMass,realMass,change_overlap U h z]

theorem change_vacuum (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (z : Signs N) (m : ℂ) : vacuum e (flipLinks U z) m = vacuum e U m := by
  simp only [vacuum,change_real_mass e U h z]

theorem change_coefficient (e : Order N) (U : Bkg N) (z : Signs N) (j : ℕ) :
    coeffAt e j (flipLinks U z) = coeffAt e j U := by
  unfold coeffAt vacuumExpansion portExpansion
  rw [center_coefficients]

theorem change_stripped (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (z : Signs N) (k : ℕ) (m : ℝ) :
    stripped e (flipLinks U z) k m = stripped e U k m := by
  rw [stripped,stripped,change_coefficient,change_vacuum e U h z]

/-- Preserve ordered fixed-row insertions, including repeated rows and a
singular mass pencil. Only the additional spectator is pulled back. -/
theorem change_ordered (β : ℝ) (b : Faces N) (sym : SymmetricFaces b) (e : Order N)
    (z : Signs N) (m : ℂ) (left : Bool) (rows : List (Model N → ℂ)) (f : Bkg N → ℂ)
    (hc : ContinuousOn f (tsupport (gaugeDensity β (changeFaces b z)))) :
    let a := value (fun U => realMass e axes U m) e left rows
    sameIntegral N (weighted β (changeFaces b z) (fun U => f U * a U))
      (weighted β b (fun U => f (flipLinks U z) * a U)) := by
  have sym' := change_symmetric b sym z
  have ht : ContinuousOn (value (fun U => realMass e axes U m) e left rows)
      (tsupport (gaugeDensity β (changeFaces b z))) := by
    apply (top_on _ (fun U hu => (support_safe β _ sym' U hu).2.1)
      e m left (rows.map (portRow axes))).congr
    exact fun U hu => axes_top e U (support_cap β _ sym' U hu) m left rows
  dsimp only
  apply change_weighted β b z _ _ (weighted_integrable _ _ _ (hc.mul ht))
  intro U hu
  simp only [Pi.mul_apply,value,change_real_mass e U (support_cap β b sym U hu) z]

theorem change_partition (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (z : Signs N) (m : ℂ) :
    partition β (changeFaces b z) e m = partition β b e m := by
  have hi := partition_integrable β _ (change_symmetric b sym z) n even e m
  exact (change_weighted β b z _ (fun U => vacuum e U m) hi
    (fun U hu => change_vacuum e U (support_cap β b sym U hu) z m)).2.2

theorem change_polynomial (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (z : Signs N) :
    partitionPoly β (changeFaces b z) e = partitionPoly β b e := by
  apply Polynomial.funext
  intro m
  rw [partition_eval β _ (change_symmetric b sym z) n even,partition_eval β b sym n even,
    change_partition β b sym n even]

/-- A cochain relation is input, not inferred from center blindness of matter. -/
theorem cohomologous_partition (β : ℝ) (b c : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (m : ℂ)
    (relation : ∃ z : Signs N, c = changeFaces b z) :
    partition β c e m = partition β b e m := by
  obtain ⟨z,rfl⟩ := relation
  exact change_partition β b sym n even e z m

/-- Integrability and equality for both undivided coefficient systems of
fixed Pauli rows. The test and the spectator are arbitrary. -/
theorem change_tests (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (z : Signs N)
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) (g : ℕ → ℂ)
    (f : Bkg N → ℂ) (hc : ContinuousOn f (tsupport (gaugeDensity β (changeFaces b z)))) :
    let p := portExpansion e rows left d
    let transfer := fun test : Majorana1655.Expansion ℂ d → ℂ =>
      sameIntegral N (weighted β (changeFaces b z) (fun U => f U * test (p U)))
        (weighted β b (fun U => f (flipLinks U z) * test (p U)))
    transfer (fun q => Majorana1655.saturation q g) ∧ transfer (fun q => Majorana1655.mass q g) := by
  let p := portExpansion e rows left d
  have hp (U : Bkg N) : p (flipLinks U z) = p U := by
    unfold p portExpansion
    rw [center_coefficients]
  have transfer (test : Majorana1655.Expansion ℂ d → ℂ)
      (ct : ContinuousOn (fun U => test (p U)) (tsupport (gaugeDensity β (changeFaces b z)))) :
      sameIntegral N (weighted β (changeFaces b z) (fun U => f U * test (p U)))
        (weighted β b (fun U => f (flipLinks U z) * test (p U))) := by
    refine change_weighted β b z (fun U => f U * test (p U)) (fun U => f (flipLinks U z) * test (p U))
      (weighted_integrable β (changeFaces b z) (fun U => f U * test (p U)) (hc.mul ct)) ?_
    intro U _
    rw [hp]
  have ct := polynomial_on β _ (change_symmetric b sym z) n even e rows left d size
  exact ⟨transfer (fun q => Majorana1655.saturation q g)
      (saturation_on _ p ct g), transfer (fun q => Majorana1655.mass q g)
      (mass_test_on _ p ct g)⟩

#print axioms central_square
#print axioms sign_xor
#print axioms sign_inverse
#print axioms sign_commutes
#print axioms flip_entry
#print axioms flip_twice
#print axioms step_flip
#print axioms travel_flip
#print axioms square_parity
#print axioms change_symmetric
#print axioms change_twice
#print axioms corrected_sign_form
#print axioms change_corrected
#print axioms change_density
#print axioms flip_eq_mul
#print axioms flip_continuous
#print axioms flip_haar
#print axioms flip_embedding
#print axioms flip_support
#print axioms change_support
#print axioms change_weighted
#print axioms change_spectator
#print axioms change_overlap
#print axioms change_kernel
#print axioms change_trace_residue
#print axioms change_real_mass
#print axioms change_vacuum
#print axioms change_coefficient
#print axioms change_stripped
#print axioms change_ordered
#print axioms change_partition
#print axioms change_polynomial
#print axioms cohomologous_partition
#print axioms change_tests
end Actual1655.EvenFlux
