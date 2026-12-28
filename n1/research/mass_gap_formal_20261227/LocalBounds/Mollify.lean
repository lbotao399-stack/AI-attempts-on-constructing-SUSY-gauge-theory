import LocalBounds.Common

/-!
# Compact time regularization of the commutant

A uniformly bounded sequence approximates L strongly on every vector.
For each positive scale the average preserves the smooth domain. A
strictly smaller diamond is enough for commutation with the average.
No spectral commutation for a self-adjoint extension is asserted.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
open Compose
open Continuum (Motion Generators Fields Charges Tests space)

set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000
local notation "Op" H:max => H →L[ℂ] H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Compose.width (n : ℕ) : ℝ := 1/((n : ℝ)+1)
theorem Compose.width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

def Compose.averageAt (V : D3.Vacuum H) (B : Op H) (n : ℕ) :=
  D3.average (D3.dilate V (width_pos n)) B

omit [CompleteSpace H] in
private theorem shifted (V : D3.Vacuum H) (B : Op H) (n : ℕ) (x : Spacetime) :
    (D3.dilate V (width_pos n)).translate B x = V.translate B (width n • x) := by
  simp only [D3.Vacuum.translate,D3.dilate,smul_neg]

theorem Compose.average_limit (V : D3.Vacuum H) (B : Op H) (u : H) :
    Tendsto (fun n => averageAt V B n u) atTop (𝓝 (B u)) := by
  let f (n : ℕ) := D3.integrand (D3.dilate V (width_pos n)) B u
  let k := D3.profile.f 0
  have ind (n : ℕ) (t : ℝ) : f n t = k t • V.translate B (width n • D3.timeVec t) u := by
    simp only [f,k,D3.integrand,shifted]
  have lim (t : ℝ) : Tendsto (fun n => f n t) atTop (𝓝 (k t • B u)) := by
    have hn : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h : Tendsto (fun n => width n • D3.timeVec t) atTop (𝓝 0) := by
      simpa only [zero_smul] using hn.smul_const (D3.timeVec t)
    have q := (((V.cont B u).tendsto 0).comp h).const_smul (k t)
    have z : V.translate B 0 = B := by simp [D3.Vacuum.translate,V.zero]
    simpa only [Function.comp_def,ind,z] using q
  have h := tendsto_integral_of_dominated_convergence (F := f)
    (f := fun t => k t • B u) (μ := volume) (fun t => ‖k t‖ * (‖B‖ * ‖u‖))
    (fun n => (D3.integrand_int _ _ _).aestronglyMeasurable)
    (((D3.profile.cont 0).integrable_of_hasCompactSupport (D3.profile.supp 0)).norm.mul_const _)
    (fun n => Eventually.of_forall fun t => by
      rw [ind,norm_smul]
      exact mul_le_mul_of_nonneg_left ((V.translate B _).le_of_opNorm_le
        (block_norm _ _ _ (V.contract _) (V.contract _)) u) (norm_nonneg _))
    (Eventually.of_forall lim)
  rw [integral_smul_const,show (∫ t, k t) = 1 from D3.profile_mass,one_smul] at h
  exact h

variable {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Motion s} {g : Generators m}
    {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    (F : Fields m t Λ) (q : Charges g F.grade)

include q in
theorem Compose.average_domain {B : Op H} (hb : ‖B‖ ≤ 1) (n : ℕ) (u : D) :
    averageAt (vacuum g) B n u ∈ D := by
  have units := charge_units q
  have core := units.smooth_domain (domain_of_sector s q.physical q.time.symm _)
  have h := (units.rescaled (width_pos n)).average_domain (core.rescale (width_pos n)) hb 0 u
  rw [D3.Vacuum.translate,neg_zero,D3.Vacuum.zero,one_mul,mul_one] at h
  exact h

omit [CompleteSpace H] in
private theorem room {x y : Spacetime} {r R w t : ℝ} (hw : 0 < w) (hr : w < R-r)
    (ht : ‖t‖ ≤ 1/16) (h : y - -(w • D3.timeVec t) ∈ diamond x r) : y ∈ diamond x R := by
  have zero : space (D3.timeVec t) = 0 := by
    ext i
    change t * (if (0:Fin 4) = i.succ then (1:ℝ) else 0) = 0
    simp [Ne.symm (Fin.succ_ne_zero i)]
  have time : D3.timeVec t 0 = t := by simp [D3.timeVec,D3.coord]
  unfold diamond at *
  simp only [mem_setOf_eq,sub_neg_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,time,
    map_add,map_smul,zero,smul_zero,add_zero] at *
  have h' := abs_sub_le (y 0) (y 0 + w*t) (x 0)
  rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos hw] at h'
  rw [Real.norm_eq_abs] at ht
  linarith [mul_le_of_le_one_right hw.le (show |t| ≤ 1 by linarith)]

private theorem commute_shift {G : Type*} [Monoid G] {a b u v : G}
    (inv : a*b = 1) (h : Commute u (b*v*a)) : Commute (a*u*b) v := by
  have h₁ : a * (b * v * a) = v * a := by rw [← mul_assoc,← mul_assoc,inv,one_mul]
  have h₂ : b * v * a * b = b * v := by rw [mul_assoc,inv,mul_one]
  have e := congrArg (fun z => a*z*b) h.eq
  dsimp only at e
  rw [mul_assoc a (u * _) b,mul_assoc u _ b,h₂,← mul_assoc a _ u,h₁] at e
  change a*u*b*v = v*(a*u*b)
  simpa only [mul_assoc] using e

theorem Compose.average_commutes (g : Generators m) {x : Spacetime} {r R : ℝ}
    {L : Op H} (comm : ∀ B ∈ F.bounded (diamond x R), Commute L B)
    {n : ℕ} (hn : width n < R-r) :
    ∀ B ∈ F.bounded (diamond x r), Commute (averageAt (vacuum g) L n) B := by
  intro B hb
  have move (t : ℝ) (ht : D3.profile.f 0 t ≠ 0) :
      Commute ((D3.dilate (vacuum g) (width_pos n)).translate L (D3.timeVec t)) B := by
    let y := width n • D3.timeVec t
    have a := shift_bounded F (-y) (W := diamond x R)
      (fun _ hy => room (width_pos n) hn (D3.short_support ht) hy) hb
    rw [neg_neg] at a
    rw [shifted]
    change Commute (m.U (-y) * L * m.U (- -y)) B
    rw [neg_neg]
    exact commute_shift (by rw [← m.add,neg_add_cancel,m.zero]) (comm _ a)
  ext u
  let W := D3.dilate (vacuum g) (width_pos n)
  change (∫ t, D3.integrand W L (B u) t) = B (∫ t, D3.integrand W L u t)
  rw [← B.integral_comp_comm (D3.integrand_int W L u)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [D3.integrand,map_smul]
  by_cases ht : D3.profile.f 0 t = 0
  · simp [ht]
  exact congrArg (fun z : H => D3.profile.f 0 t • z) (DFunLike.congr_fun (move t ht).eq u)

#print axioms XuGap.Compose.width_pos
#print axioms XuGap.Compose.average_limit
#print axioms XuGap.Compose.average_domain
#print axioms XuGap.Compose.average_commutes
end XuGap
