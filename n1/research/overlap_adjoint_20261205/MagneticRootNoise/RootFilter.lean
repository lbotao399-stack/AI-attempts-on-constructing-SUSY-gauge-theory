import RootResponse
import RootModes

/-!
# A nonnegative finite-range residual with quadratically improving bandwidth
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology

def rootFactor (k : ℕ) := ((2:ℝ)^k)^2/16

def rootFejer (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => rootFejer t k - rootFactor k * t * rootFejer t k ^ 2

theorem rootFactor.pos (k : ℕ) : 0 < rootFactor k := by unfold rootFactor; positivity

theorem rootFactor.succ (k : ℕ) : rootFactor (k+1) = 4 * rootFactor k := by
  rw [rootFactor,rootFactor,pow_succ]
  ring

theorem rootFejer.bounds {t : ℝ} (a : 0 ≤ t) (b : t ≤ 16) (k : ℕ) :
    0 ≤ rootFejer t k ∧ rootFejer t k ≤ 1 ∧ rootFactor k * t * rootFejer t k ≤ 1 := by
  induction k with
  | zero =>
    norm_num [rootFejer,rootFactor]
    linarith
  | succ k ih =>
    obtain ⟨p,u,v⟩ := ih
    rw [rootFejer,rootFactor.succ]
    refine ⟨?_,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_right v p]
    · exact (sub_le_self _ (by have := rootFactor.pos k; positivity)).trans u
    linarith only [sq_nonneg (1-2*rootFactor k*t*rootFejer t k)]

theorem rootFejer.tail {t : ℝ} (a : 0 < t) (b : t ≤ 16) (k : ℕ) :
    rootFejer t k ≤ 16 / ((2:ℝ)^k)^2 * t⁻¹ := by
  rw [←div_eq_mul_inv,le_div_iff₀ a]
  have u := (rootFejer.bounds a.le b k).2.2
  unfold rootFactor at u
  rw [le_div_iff₀ (by positivity)]
  linarith only [u]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootFactor.pos
#print axioms XuGap.MagneticGrid.Centered.rootFactor.succ
#print axioms XuGap.MagneticGrid.Centered.rootFejer.bounds
#print axioms XuGap.MagneticGrid.Centered.rootFejer.tail

/-!
# Real-space recursion and exact mode of the finite correction
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
open XuGap.NativeFourier947 (character character_norm character_sum character_symm)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.NativeFourierParseval947 (transform transform_parseval_inner)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_positive)
open XuGap.ActualMagneticSignedPaths (Step)

def rootFilter : ℕ → (Site n → ℝ) → Site n → ℝ
  | 0, w => w
  | k+1, w => rootFilter k w - rootFactor k • rootStencil (rootFilter k (rootFilter k w))

def rootTrial (x : Site n) : ℕ → Site n → ℝ
  | 0 => 0
  | k+1 => rootTrial x k + rootFactor k • rootFilter k (rootFilter k (rootImpulse x))

theorem rootFilter.mode (k : ℕ) (w : Site n → ℝ) (l : FlatSite n) :
    rootMode (rootFilter k w) l = (rootFejer (freqEnergy l) k:ℂ) * rootMode w l := by
  induction k generalizing w with
  | zero => simp [rootFilter,rootFejer]
  | succ k ih =>
    rw [rootFilter,sub_eq_add_neg,←neg_smul,rootMode.plus,rootMode.stencil,ih,ih,ih,rootFejer]
    push_cast
    ring

theorem rootTrial.residual (x : Site n) (k : ℕ) (l : FlatSite n) :
    rootWave l x - (freqEnergy l:ℂ) * rootMode (rootTrial x k) l =
      (rootFejer (freqEnergy l) k:ℂ) * rootWave l x := by
  induction k with
  | zero => simp [rootTrial,rootMode,rootFejer]
  | succ k ih =>
    rw [rootTrial,rootMode.plus,rootFilter.mode,rootFilter.mode,rootMode.impulse,rootFejer]
    push_cast
    linear_combination ih

theorem rootTrial.error (a : rootGreen x f) (k : ℕ) (l : FlatSite n) :
    freqEnergy l * ‖rootMode (f-rootTrial x k) l‖^2 =
      (freqEnergy l)⁻¹ * rootFejer (freqEnergy l) k ^ 2 := by
  by_cases e : l = 0
  · simp [e,energy_center]
  have p : 0 < freqEnergy l := freq_positive l e
  have q : (freqEnergy l:ℂ) * rootMode (f-rootTrial x k) l =
      (rootFejer (freqEnergy l) k:ℂ) * rootWave l x := by
    rw [rootMode.minus,mul_sub,a.mode l e,rootTrial.residual]
  have b : ‖(freqEnergy l:ℂ) * rootMode (f-rootTrial x k) l‖^2 =
      ‖(rootFejer (freqEnergy l) k:ℂ) * rootWave l x‖^2 := congrArg (fun z : ℂ => ‖z‖^2) q
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,rootWave.unit,mul_one,mul_pow,sq_abs] at b
  rw [inv_mul_eq_div,← b]
  apply (eq_div_iff p.ne').mpr
  ring

theorem rootTrial.energy (a : rootGreen x f) (k : ℕ) :
    (n:ℝ)^4 * rootEnergy (f-rootTrial x k) (f-rootTrial x k) =
      ∑ l : FlatSite n, (freqEnergy l)⁻¹ * rootFejer (freqEnergy l) k ^ 2 := by
  rw [rootEnergy.fourier]
  exact sum_congr rfl fun l _ => rootTrial.error a k l

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootFilter.mode
#print axioms XuGap.MagneticGrid.Centered.rootTrial.residual
#print axioms XuGap.MagneticGrid.Centered.rootTrial.error
#print axioms XuGap.MagneticGrid.Centered.rootTrial.energy

/-!
# Finite propagation in the original directed nearest-neighbor graph
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
open XuGap.NativeFourier947 (character character_norm character_sum character_symm)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.NativeFourierParseval947 (transform transform_parseval_inner)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_positive)
open XuGap.ActualMagneticSignedPaths (Step)

theorem rootReach.append (z : Site n) (p q : List Step) :
    endSite (p++q) z = endSite q (endSite p z) := by
  induction p generalizing z with
  | nil => rfl
  | cons s p ih => rw [List.cons_append,endSite,endSite,ih]

theorem rootStencil.near {z : Site n} (b : rootStencil f z ≠ 0) :
    ∃ p : List Step, p.length ≤ 1 ∧ f (endSite p z) ≠ 0 := by
  by_contra! e
  apply b
  have a : f z = 0 := e [] (by decide)
  refine sum_eq_zero fun i _ => ?_
  have v : f (advance z i) = 0 := e [(i,true)] le_rfl
  have w : f (retreat z i) = 0 := e [(i,false)] le_rfl
  rw [a,v,w]
  ring

theorem rootFilter.near {k : ℕ} {z : Site n} (b : rootFilter k f z ≠ 0) :
    ∃ p : List Step, p.length < 2^k ∧ f (endSite p z) ≠ 0 := by
  induction k generalizing z f with
  | zero => exact ⟨[],by decide,b⟩
  | succ k ih =>
    rw [pow_succ]
    by_cases r : rootFilter k f z = 0
    · have t : rootStencil (rootFilter k (rootFilter k f)) z ≠ 0 := by
        intro t
        apply b
        simp only [rootFilter,Pi.sub_apply,Pi.smul_apply,r,t,smul_zero,sub_zero]
      obtain ⟨a,ha,u⟩ := rootStencil.near t
      obtain ⟨p,hp,v⟩ := ih u
      obtain ⟨q,hq,w⟩ := ih v
      exact ⟨a++p++q,by simp only [List.length_append]; omega,by rw [rootReach.append,rootReach.append]; exact w⟩
    obtain ⟨p,hp,v⟩ := ih r
    exact ⟨p,by omega,v⟩

theorem rootTrial.near {k : ℕ} {z : Site n} (b : rootTrial x k z ≠ 0) :
    ∃ p : List Step, p.length+1 < 2^k ∧ endSite p z = x := by
  induction k with
  | zero => exact (b rfl).elim
  | succ k ih =>
    rw [pow_succ]
    by_cases r : rootTrial x k z = 0
    · have t : rootFilter k (rootFilter k (rootImpulse x)) z ≠ 0 := by
        intro t
        apply b
        simp only [rootTrial,Pi.add_apply,Pi.smul_apply,r,t,smul_zero,add_zero]
      obtain ⟨p,hp,v⟩ := rootFilter.near t
      obtain ⟨q,hq,w⟩ := rootFilter.near v
      refine ⟨p++q,by rw [List.length_append]; omega,?_⟩
      rw [rootReach.append]
      by_contra e
      exact w (if_neg e)
    obtain ⟨p,hp,v⟩ := ih r
    exact ⟨p,by omega,v⟩

theorem rootTrial.link {k : ℕ} {e : Link n} (b : rootEdge (rootTrial x k) e ≠ 0) :
    (∃ p : List Step, p.length < 2^k ∧ endSite p e.1 = x) ∧
    (∃ q : List Step, q.length < 2^k ∧ endSite q (headSite e) = x) := by
  by_cases u : rootTrial x k e.1 = 0
  · have v : rootTrial x k (headSite e) ≠ 0 := by
      intro h
      exact b (sub_eq_zero.mpr (u.trans h.symm))
    obtain ⟨q,hq,r⟩ := rootTrial.near v
    exact ⟨⟨(e.2,true)::q,hq,r⟩,⟨q,by omega,r⟩⟩
  obtain ⟨p,hp,t⟩ := rootTrial.near u
  exact ⟨⟨p,by omega,t⟩,⟨(e.2,false)::p,hp,by simp [endSite,neighbor,headSite,forward_back,t]⟩⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootReach.append
#print axioms XuGap.MagneticGrid.Centered.rootStencil.near
#print axioms XuGap.MagneticGrid.Centered.rootFilter.near
#print axioms XuGap.MagneticGrid.Centered.rootTrial.near
#print axioms XuGap.MagneticGrid.Centered.rootTrial.link
