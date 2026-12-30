import JetDefs

/-! The actual signed shifts on the transverse Pauli rotation.
On each R wrap the AP sign cancels against the original color
characters of both the x and the z directions. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def turnResponse (s : ℝ) (c : Slot) : ℂ :=
  if c = (0,2) then (Real.cos s : ℂ) else
    if c = (0,0) then (Real.sin s : ℂ) else 0

theorem turn_inverse (s : ℝ) : (turn s)⁻¹ = turn (-s) := by
  apply group.mat_injective
  change fund (turn s)⁻¹ = fund (turn (-s))
  rw [fund_inv,turn_fund,turn_fund]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnMat, Matrix.star_apply, -Complex.ofReal_sin, -Complex.ofReal_cos]

set_option maxHeartbeats 1100000 in
theorem turn_column (s : ℝ) (c : Slot) :
    (rotateMatter axes (turn (s/2))).val c (0,2) = turnResponse s c := by
  have h : s = 2 * (s / 2) := by ring
  rw [axes_matter]
  obtain ⟨k,r⟩ := c
  have he : k = 0 := Subsingleton.elim _ _
  subst k
  conv_rhs => rw [h]
  change (1 : Op (Fin 1)) 0 0 * ad (turn (s/2)) r 2 = _
  rw [Matrix.one_apply_eq, one_mul]
  simp only [ad, Matrix.of_apply, Transport.coeff, Matrix.trace_fin_two, Matrix.mul_apply]
  fin_cases r <;> simp [turnResponse,generator,pauli,turn_fund,turnMat,
    Matrix.star_apply,F,Fin.sum_univ_succ,Real.cos_two_mul',Real.sin_two_mul,
    -Complex.ofReal_sin,-Complex.ofReal_cos] <;>
    ring_nf <;> simp [Complex.I_sq]
  ring

theorem turn_row (s : ℝ) (c : Slot) :
    star ((rotateMatter axes (turn (s/2))).val (0,2) c) = turnResponse (-s) c := by
  rw [← Matrix.star_apply]
  change (rotateMatter axes (turn (s/2)))⁻¹.val c (0,2) = _
  rw [← map_inv, turn_inverse, ← neg_div, turn_column]

def signal (l : Label) (x : Site N) (i : Axis) : ℝ :=
  cutProfile (sideL l) (axisA l) (axisB l) x i

theorem signal_left (l : Label) (exc : exceptional l = true)
    (x : Site N) (i : Axis) (hi : i ∈ blockL l) : signal l x i = 0 := by
  obtain ⟨_,ha,hb,_⟩ := cut_spec l exc
  simp [signal,cutProfile, ne_of_mem_of_not_mem hi ha,ne_of_mem_of_not_mem hi hb]

theorem signal_back (l : Label) (exc : exceptional l = true)
    (x : Site N) (i : Axis) : signal l ((advance i).symm x) i = signal l x i := by
  by_cases hi : i ∈ blockL l
  · rw [signal_left l exc _ _ hi, signal_left l exc _ _ hi]
  have he : cutPhase (sideL l) (x-step i) = cutPhase (sideL l) x := by
    unfold cutPhase
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : j = i
    · subst j
      simp [sideL,hi]
    simp [e]
  simp only [signal,cutProfile,show (advance i).symm x = x-step i from rfl,he]

theorem curve_entry (l : Label) (t : ℝ) (x : Site N) (i : Axis) (c d : Slot) :
    seam (anticut N) x i * (rotateMatter axes (curve N l t (x,i))).val c d =
      (rotateMatter axes (turn (t * signal l x i / 2))).val c d *
      mix (effective (sideR l) (sideL l) d.2) x i := by
  let R := (rotateMatter axes (turn (t * signal l x i / 2))).val
  let P := (rotateMatter axes (links (N:=N) (sideR l) (sideL l) (x,i))).val
  unfold curve cutPath
  rw [map_mul]
  change seam (anticut N) x i * (R * P) c d = R c d * _
  rw [Matrix.mul_apply,Finset.mul_sum]
  have stepE (j : Slot) : seam (anticut N) x i * (R c j * P j d) =
      R c j * (if j = d then mix (effective (sideR l) (sideL l) d.2) x i else 0) := by
    rw [mul_left_comm]
    exact congrArg (R c j * ·) (effective_action N _ _ d x i j)
  simp [stepE,mul_ite]

theorem curve_column (l : Label) (t : ℝ) (x : Site N) (i : Axis) (c : Slot) :
    seam (anticut N) x i * (rotateMatter axes (curve N l t (x,i))).val c (0,2) =
      turnResponse (t * signal l x i) c := by
  rw [curve_entry,turn_column]
  have e : effective (sideR l) (sideL l) 2 i = false := cut_effective_z _ _
  simp [mix,e]

theorem curve_row (l : Label) (exc : exceptional l = true)
    (t : ℝ) (x : Site N) (i : Axis) (c : Slot) :
    star (seam (anticut N) x i * (rotateMatter axes (curve N l t (x,i))).val (0,2) c) =
      turnResponse (-(t * signal l x i)) c := by
  rw [curve_entry, star_mul', turn_row]
  by_cases hc : c = (0,2)
  · subst c
    have e : effective (sideR l) (sideL l) 2 i = false := cut_effective_z _ _
    simp [mix,e]
  by_cases hd : c = (0,0)
  · subst c
    by_cases hi : i ∈ blockL l
    · simp [signal_left l exc x i hi,turnResponse]
    have e : effective (sideR l) (sideL l) 0 i = false :=
      (cut_effective_x (blockL l) i).trans (decide_eq_false hi)
    simp [mix,e]
  simp [turnResponse,hc,hd]

theorem path_cont (N : Side) (l : Label) : ContinuousAt (jetA N l) 0 := by
  let P := twist (star (fieldU N axes))
  have pc : Continuous P := P.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have f : Continuous (curve N l) := cutPath_cont N _ _ _ _
  have hc : Continuous (fun t => P (physicalFrame (curve N l t)).H) :=
    pc.comp ((kernel_continuous N).comp f)
  have e : jetA N l = fun t => spin N Slot grading * P (physicalFrame (curve N l t)).H := by
    funext t
    rw [show P = twist (star (fieldU N axes)) from rfl, rotate_H]
    let W := rotated axes (curve N l t)
    change W.H0 = W.chir * W.H
    rw [WilsonFrame.H, ← mul_assoc, W.chirSq, one_mul]
  rw [e]
  exact (continuous_const.mul hc).continuousAt

theorem shift_entry (N : Side) (l : Label) (exc : exceptional l = true)
    (U : Bkg N) (i : Axis) (x : Site N) (r : SpinIdx) (c : Slot) (j : SpinIdx) :
    ((rotated axes U).T i * cutBasis N l) (x,r,c) j =
      (seam (anticut N) x i * (rotateMatter axes (U (x,i))).val c (0,2)) *
        ((normF N)⁻¹ * (1 : Op SpinIdx) r j) := by
  change (shift (rotateMatter axes) U (anticut N) i * cutBasis N l) (x,r,c) j = _
  rw [shift, rowBlock]
  simp [hop, color, Fintype.sum_prod_type, basis_entry N l exc, Matrix.one_apply, ite_mul, mul_ite]

theorem back_entry (N : Side) (l : Label) (exc : exceptional l = true)
    (U : Bkg N) (i : Axis) (x : Site N) (r : SpinIdx) (c : Slot) (j : SpinIdx) :
    (star ((rotated axes U).T i) * cutBasis N l) (x,r,c) j =
      star (seam (anticut N) ((advance i).symm x) i *
        (rotateMatter axes (U ((advance i).symm x,i))).val (0,2) c) *
        ((normF N)⁻¹ * (1 : Op SpinIdx) r j) := by
  change (star (shift (rotateMatter axes) U (anticut N) i) * cutBasis N l) (x,r,c) j = _
  rw [shift,jump_star,rowBlock]
  simp [hop, color, Fintype.sum_prod_type, basis_entry N l exc, Matrix.star_apply,
    Matrix.one_apply, ite_mul, mul_ite, apply_ite star]
  by_cases e : r = j <;> simp [e, Ne.symm]

def cosinePart (N : Side) (l : Label) (i : Axis) (t : ℝ) : Plane N :=
  Matrix.of fun r j => if r.2.2 = (0,2) then
    (1 - (Real.cos (t * signal l r.1 i) : ℂ)) * ((normF N)⁻¹ * (1 : Op SpinIdx) r.2.1 j)
    else 0

def sinePart (N : Side) (l : Label) (i : Axis) (M : Op SpinIdx) (t : ℝ) : Plane N :=
  Matrix.of fun r j => if r.2.2 = (0,0) then
    (Real.sin (t * signal l r.1 i) : ℂ) * ((normF N)⁻¹ * M r.2.1 j)
    else 0

theorem jet_lap (N : Side) (l : Label) (exc : exceptional l = true)
    (i : Axis) (t : ℝ) :
    (rotated axes (curve N l t)).lap i * cutBasis N l = cosinePart N l i t := by
  rw [WilsonFrame.lap, Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.add_mul]
  ext ⟨x,r,c⟩ j
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,basis_entry N l exc,
    shift_entry N l exc,back_entry N l exc,curve_column,curve_row l exc,signal_back l exc]
  simp only [cosinePart,Matrix.of_apply,turnResponse,Real.sin_neg,Real.cos_neg,
    Complex.ofReal_neg,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  split_ifs <;> ring

theorem jet_diff (N : Side) (l : Label) (exc : exceptional l = true)
    (i : Axis) (t : ℝ) :
    (rotated axes (curve N l t)).diff i * cutBasis N l = sinePart N l i 1 t := by
  rw [WilsonFrame.diff,Matrix.smul_mul,Matrix.sub_mul]
  ext ⟨x,r,c⟩ j
  rw [Matrix.smul_apply,Matrix.sub_apply,shift_entry N l exc,back_entry N l exc,
    curve_column,curve_row l exc,signal_back l exc]
  simp only [sinePart,Matrix.of_apply,turnResponse,Real.sin_neg,Real.cos_neg,
    Complex.ofReal_neg,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  by_cases h : c = (0,2)
  · subst c
    simp
  rw [if_neg h,if_neg h]
  split <;> ring

theorem jet_spin (N : Side) (l : Label) (i : Axis) (M : Op SpinIdx) (t : ℝ) :
    spin N Slot M * sinePart N l i 1 t = sinePart N l i M t := by
  ext ⟨x,r,c⟩ j
  rw [spin,rowBlock]
  simp [Fintype.sum_prod_type,sinePart, Matrix.one_apply, ite_mul, mul_ite]
  split <;> ring

theorem sine_compression (N : Side) (l : Label) (exc : exceptional l = true)
    (i : Axis) (M : Op SpinIdx) (t : ℝ) :
    (cutBasis N l)ᴴ * sinePart N l i M t = 0 := by
  ext r j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun ⟨x,k,c⟩ _ => ?_
  rw [Matrix.conjTranspose_apply,basis_entry N l exc]
  by_cases h : c = (0,2)
  · subst c
    simp [sinePart]
  simp [h]

theorem cosine_neg (N : Side) (l : Label) (i : Axis) (t : ℝ) :
    cosinePart N l i (-t) = cosinePart N l i t := by
  ext ⟨x,r,c⟩ j
  simp [cosinePart, neg_mul]

theorem sine_neg (N : Side) (l : Label) (i : Axis) (M : Op SpinIdx) (t : ℝ) :
    sinePart N l i M (-t) = -sinePart N l i M t := by
  ext ⟨x,r,c⟩ j
  simp [sinePart, neg_mul, -Complex.ofReal_sin]
  split <;> simp

theorem path_formula (N : Side) (l : Label) (exc : exceptional l = true) (t : ℝ) :
    (jetA N l t + 1) * cutBasis N l =
      ∑ i : Axis, (cosinePart N l i t + sinePart N l i (gammaOp i) t) := by
  rw [jetA,WilsonFrame.H0,neg_add_cancel_comm,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WilsonFrame.inc,Matrix.add_mul,jet_lap N l exc,Matrix.mul_assoc,jet_diff N l exc]
  exact congrArg (_ + ·) (jet_spin N l i (gammaOp i) t)

theorem path_reverse (N : Side) (l : Label) (exc : exceptional l = true) (t : ℝ) :
    (star (jetA N l t) + 1) * cutBasis N l =
      (jetA N l (-t) + 1) * cutBasis N l := by
  rw [path_formula N l exc,jetA,WilsonFrame.H0,star_add,star_neg,star_one,
    star_sum,neg_add_cancel_comm,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WilsonFrame.star_inc,Matrix.sub_mul,jet_lap N l exc,Matrix.mul_assoc,jet_diff N l exc,
    cosine_neg,sine_neg,← sub_eq_add_neg]
  exact congrArg (_ - ·) (jet_spin N l i (gammaOp i) t)

theorem path_base (N : Side) (l : Label) (exc : exceptional l = true) :
    jetA N l 0 * cutBasis N l = -cutBasis N l := by
  have eq := path_formula N l exc 0
  rw [Matrix.add_mul,Matrix.one_mul] at eq
  apply eq_neg_of_add_eq_zero_left
  rw [eq]
  apply Finset.sum_eq_zero
  intro i _
  ext r j
  simp [cosinePart,sinePart]

theorem path_star_base (N : Side) (l : Label) (exc : exceptional l = true) :
    star (jetA N l 0) * cutBasis N l = -cutBasis N l := by
  have eq := path_reverse N l exc 0
  rw [neg_zero,Matrix.add_mul,Matrix.add_mul,add_left_inj] at eq
  exact eq.trans (path_base N l exc)

theorem path_skew (N : Side) (l : Label) (exc : exceptional l = true) (t : ℝ) :
    (cutBasis N l)ᴴ * (jetA N l t - star (jetA N l t)) * cutBasis N l = 0 := by
  have eq (s : ℝ) : (cutBasis N l)ᴴ * ((jetA N l s + 1) * cutBasis N l) =
      ∑ i : Axis, (cutBasis N l)ᴴ * cosinePart N l i s := by
    rw [path_formula N l exc, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_add,sine_compression N l exc,add_zero]
  rw [Matrix.mul_assoc,show jetA N l t - star (jetA N l t) =
      jetA N l t + 1 - (star (jetA N l t) + 1) by abel,
    Matrix.sub_mul,Matrix.mul_sub,path_reverse N l exc,eq,eq]
  simp only [cosine_neg,sub_self]

def jetEach (N : Side) (l : Label) (i : Axis) : Plane N :=
  Matrix.of fun r j => if r.2.2 = (0,0) then
    (signal l r.1 i : ℂ) * ((normF N)⁻¹ * gammaOp i r.2.1 j) else 0

theorem signal_sum (l : Label) (exc : exceptional l = true) {N : Side} (x : Site N) (i : Axis) :
    signal l x i =
      (if i = axisA l then Real.cos (cutPhase (sideL l) x) else 0) +
      (if i = axisB l then Real.sin (cutPhase (sideL l) x) else 0) := by
  by_cases h : i = axisA l
  · subst i
    simp [signal,cutProfile,(cut_spec l exc).2.2.2.1]
  simp [signal,cutProfile,h]

theorem jetEach_sum (N : Side) (l : Label) (exc : exceptional l = true) :
    ∑ i : Axis, jetEach N l i = jetY N l := by
  ext ⟨x,r,c⟩ j
  by_cases hc : c = (0,0)
  · simp [Matrix.sum_apply,jetEach,jetY,jetWave,hc,signal_sum l exc,apply_ite Complex.ofReal,
      add_mul,ite_mul, Finset.sum_add_distrib,Complex.real_smul]
    ring
  simp [Matrix.sum_apply,jetEach,jetY,jetWave,hc]

theorem jetEach_deriv (N : Side) (l : Label) (i : Axis) (r : Model N) (j : SpinIdx) :
    HasDerivAt (fun t => (cosinePart N l i t + sinePart N l i (gammaOp i) t) r j)
      (jetEach N l i r j) (0 : ℝ) := by
  have h := (hasDerivAt_id' (0:ℝ)).mul_const (signal l r.1 i)
  have hc : HasDerivAt (fun t => cosinePart N l i t r j) 0 (0 : ℝ) := by
    by_cases e : r.2.2 = (0,2)
    · simp only [cosinePart,Matrix.of_apply,if_pos e]
      simpa only [zero_mul,Real.sin_zero,neg_zero,Complex.ofReal_zero] using
        (h.cos.ofReal_comp.const_sub 1).mul_const ((normF N)⁻¹ * (1 : Op SpinIdx) r.2.1 j)
    simp only [cosinePart,Matrix.of_apply,if_neg e]
    exact hasDerivAt_const _ _
  have hs : HasDerivAt (fun t => sinePart N l i (gammaOp i) t r j) (jetEach N l i r j)
      (0 : ℝ) := by
    by_cases e : r.2.2 = (0,0)
    · simp only [sinePart,jetEach,Matrix.of_apply,if_pos e]
      simpa only [zero_mul,Real.cos_zero,one_mul] using
        h.sin.ofReal_comp.mul_const ((normF N)⁻¹ * gammaOp i r.2.1 j)
    simp only [sinePart,jetEach,Matrix.of_apply,if_neg e]
    exact hasDerivAt_const _ _
  simpa only [zero_add, Matrix.add_apply] using hc.fun_add hs

theorem path_deriv (N : Side) (l : Label) (exc : exceptional l = true)
    (r : Model N) (j : SpinIdx) :
    HasDerivAt (fun t => ((jetA N l t + 1) * cutBasis N l : Plane N) r j)
      (jetY N l r j) (0 : ℝ) := by
  rw [← jetEach_sum N l exc]
  simp only [path_formula N l exc,Matrix.sum_apply]
  exact HasDerivAt.fun_sum (fun i _ => jetEach_deriv N l i r j)

theorem path_first (N : Side) (l : Label) (exc : exceptional l = true) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • ((jetA N l t + 1) * cutBasis N l))
      (𝓝[≠] 0) (𝓝 (jetY N l)) := by
  have h0 : (jetA N l 0 + 1) * cutBasis N l = 0 := by
    rw [Matrix.add_mul,Matrix.one_mul,path_base N l exc,neg_add_cancel]
  refine tendsto_pi_nhds.mpr (fun r => tendsto_pi_nhds.mpr fun j => ?_)
  simpa only [zero_add,h0,Matrix.zero_apply,sub_zero,Complex.real_smul,Complex.ofReal_inv,
    Matrix.smul_apply,smul_eq_mul] using (path_deriv N l exc r j).tendsto_slope_zero

theorem path_star_first (N : Side) (l : Label) (exc : exceptional l = true) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • ((star (jetA N l t) + 1) * cutBasis N l))
      (𝓝[≠] 0) (𝓝 (-jetY N l)) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.continuousWithinAt
        (x := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_ne_zero.mpr ht
  simpa only [Function.comp_def,Complex.ofReal_neg, inv_neg, neg_smul, neg_neg,
    path_reverse N l exc] using ((path_first N l exc).comp hn).neg

#print axioms turn_inverse
#print axioms turn_column
#print axioms turn_row
#print axioms signal_left
#print axioms signal_back
#print axioms curve_entry
#print axioms curve_column
#print axioms curve_row
#print axioms path_cont
#print axioms shift_entry
#print axioms back_entry
#print axioms jet_lap
#print axioms jet_diff
#print axioms jet_spin
#print axioms sine_compression
#print axioms cosine_neg
#print axioms sine_neg
#print axioms path_formula
#print axioms path_reverse
#print axioms path_base
#print axioms path_star_base
#print axioms path_skew
#print axioms signal_sum
#print axioms jetEach_sum
#print axioms jetEach_deriv
#print axioms path_deriv
#print axioms path_first
#print axioms path_star_first
end Actual1655.EvenFlux
