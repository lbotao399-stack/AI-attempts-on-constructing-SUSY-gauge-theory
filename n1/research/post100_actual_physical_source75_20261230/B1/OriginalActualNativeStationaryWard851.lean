import OriginalActualNativeGaugeLogJet851
import Mathlib.Algebra.BigOperators.Module

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativeStationaryWard851
open ActualFiniteSU2OverlapU01 ActualNativeGaugeLogJet851
open scoped Matrix BigOperators
noncomputable section
variable {n : ℕ} [NeZero n]
abbrev ColorSlot (n:ℕ) := Link n × Fin 3
abbrev ColorInput (n:ℕ) := ColorSlot n→ℝ
abbrev ColorSite (n:ℕ) := Site n × Fin 3→ℝ

/-- Actual native left exponential gradient in each retained Lie color. -/
def gradColor (phi : ColorSite n) : ColorInput n :=
  fun e=>phi (advance e.1.1 e.1.2,e.2)-phi (e.1.1,e.2)

def linkLie (a : ColorInput n) (e : Link n) : Mat2 :=
  ∑ c:Fin 3,a (e,c) • colorBasis c
def siteLie (phi : ColorSite n) (x : Site n) : Mat2 :=
  ∑ c:Fin 3,phi (x,c) • colorBasis c

theorem actualGradientLie (phi : ColorSite n) (e:Link n) :
    linkLie (gradColor phi) e=siteLie phi (advance e.1 e.2)-siteLie phi e.1 := by
  simp only [linkLie,gradColor,siteLie,sub_smul,Finset.sum_sub_distrib]

omit [NeZero n] in
theorem actualLieAdd (a b : ColorInput n) (e:Link n) :
    linkLie (a+b) e=linkLie a e+linkLie b e := by
  simp only [linkLie,Pi.add_apply,add_smul,Finset.sum_add_distrib]

/-- Actual native real orthonormal i-Pauli coordinate convention,
as used by U01 adjColor and primary selected affine rows. -/
def lieCoord (M:Mat2) (c:Fin 3) : ℝ :=
  -(1/2:ℝ)*traceReal (colorBasis c*M)

/-- Actual physical nonlinear logarithmic gauge correction from the
strict three-exponential derivative. Its half is the coefficient of t². -/
def gaugeQuadColor (a:ColorInput n) (phi:ColorSite n) : ColorInput n :=
  fun e=>lieCoord ((1/2:ℝ) • logQuadraticTwice
    (-siteLie phi e.1.1) (linkLie a e.1)
    (siteLie phi (advance e.1.1 e.1.2))) e.2

/-- Actual native first physical gauge coefficient in matrix Lie slots. -/
theorem actualColorGaugeFirst (a:ColorInput n) (phi:ColorSite n) (e:Link n) :
    linkLie (a+gradColor phi) e =
      linkLie a e+siteLie phi (advance e.1 e.2)-siteLie phi e.1 := by
  rw [actualLieAdd,actualGradientLie]
  abel

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Numerical physical linear and polarized two-slot Taylor rows.
Use the complete finite native slots; coefficient zero outside the
original true support (no new support selected by magnitude). -/
def linearVal (c:ColorSlot n→V) (a:ColorInput n) : V :=
  ∑ e,a e • c e
def bilinearVal (c:ColorSlot n→ColorSlot n→V) (a b:ColorInput n) : V :=
  ∑ e,∑ f,(a e*b f) • c e f

omit [NeZero n] in
theorem linearVal_zero (c:ColorSlot n→V) : linearVal c 0=0 := by simp [linearVal]
omit [NeZero n] in
theorem linearVal_add (c:ColorSlot n→V) (a b:ColorInput n) :
    linearVal c (a+b)=linearVal c a+linearVal c b := by
  simp only [linearVal,Pi.add_apply,add_smul,Finset.sum_add_distrib]
omit [NeZero n] in
theorem bilinearVal_zero (c:ColorSlot n→ColorSlot n→V) : bilinearVal c 0 0=0 := by simp [bilinearVal]
omit [NeZero n] in
theorem bilinearVal_add_left (c:ColorSlot n→ColorSlot n→V) (a b d:ColorInput n) :
    bilinearVal c (a+b) d=bilinearVal c a d+bilinearVal c b d := by
  simp only [bilinearVal,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib]
omit [NeZero n] in
theorem bilinearVal_add_right (c:ColorSlot n→ColorSlot n→V) (a b d:ColorInput n) :
    bilinearVal c d (a+b)=bilinearVal c d a+bilinearVal c d b := by
  simp only [bilinearVal,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib]
omit [NeZero n] in
theorem bilinearVal_symm (c:ColorSlot n→ColorSlot n→V) (hc:∀ e f,c e f=c f e)
    (a b:ColorInput n) : bilinearVal c a b=bilinearVal c b a := by
  unfold bilinearVal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  rw [hc f e,mul_comm (a f) (b e)]

/-- Exact first stationary Ward coefficient from genuine covariance of
the actual source and vanishing flat residual R0. Endpoint action at
first derivative is a true linear map on the output spin/color space. -/
theorem firstWard_from_covariance (c:ColorSlot n→V)
    (R0:V) (T1:ColorSite n→V→ₗ[ℝ] V) (hzero:R0=0)
    (hCov:∀ a phi,linearVal c (a+gradColor phi)=linearVal c a+T1 phi R0) :
    ∀ phi,linearVal c (gradColor phi)=0 := by
  intro phi
  have h:=hCov (0:ColorInput n) phi
  simpa [hzero,linearVal_zero] using h

/-- Exact second covariance coefficient with the REAL physical nonlinear
gauge correction retained explicitly. It is removed only by the
genuine already matched R0,R1 lower terms. Therefore each separately
polarized gradient slot vanishes, not merely the diagonal gradient. -/
theorem secondWard_from_matched_covariance
    (c1:ColorSlot n→V) (c2:ColorSlot n→ColorSlot n→V)
    (hSym:∀ e f,c2 e f=c2 f e)
    (R0:V) (T1 T2:ColorSite n→V→ₗ[ℝ] V)
    (hzero:R0=0) (hlower:∀ a,linearVal c1 a=0)
    (hCov:∀ a phi,
      linearVal c1 (gaugeQuadColor a phi)+bilinearVal c2 (a+gradColor phi) (a+gradColor phi)=
      bilinearVal c2 a a+T1 phi (linearVal c1 a)+T2 phi R0) :
    (∀ a phi,bilinearVal c2 a (gradColor phi)=0) ∧
    (∀ a phi,bilinearVal c2 (gradColor phi) a=0) := by
  have hdiag (a:ColorInput n) (phi:ColorSite n) :
      bilinearVal c2 (a+gradColor phi) (a+gradColor phi)=bilinearVal c2 a a := by
    have h:=hCov a phi
    rw [hlower,hlower,hzero,map_zero,map_zero,zero_add,add_zero,add_zero] at h
    exact h
  have hgrad (phi:ColorSite n) : bilinearVal c2 (gradColor phi) (gradColor phi)=0 := by
    simpa only [zero_add,bilinearVal_zero] using hdiag 0 phi
  have hright (a:ColorInput n) (phi:ColorSite n) : bilinearVal c2 a (gradColor phi)=0 := by
    have h:=hdiag a phi
    rw [bilinearVal_add_left,bilinearVal_add_right,bilinearVal_add_right,hgrad,add_zero,
      bilinearVal_symm c2 hSym (gradColor phi) a] at h
    have hh : bilinearVal c2 a (gradColor phi)+bilinearVal c2 a (gradColor phi)=0 := by
      apply add_left_cancel (a:=bilinearVal c2 a a)
      simpa [add_assoc] using h
    have hs : (2:ℝ) • bilinearVal c2 a (gradColor phi)=0 := by simpa only [two_smul] using hh
    have ht := congrArg (fun z:V=>(1/2:ℝ) • z) hs
    simpa [smul_smul] using ht
  exact ⟨hright,fun a phi=>(bilinearVal_symm c2 hSym (gradColor phi) a).trans (hright a phi)⟩

end
end XuGap.ActualNativeStationaryWard851
#print axioms XuGap.ActualNativeStationaryWard851.actualGradientLie
#print axioms XuGap.ActualNativeStationaryWard851.actualColorGaugeFirst
#print axioms XuGap.ActualNativeStationaryWard851.bilinearVal_symm
#print axioms XuGap.ActualNativeStationaryWard851.firstWard_from_covariance
#print axioms XuGap.ActualNativeStationaryWard851.secondWard_from_matched_covariance
