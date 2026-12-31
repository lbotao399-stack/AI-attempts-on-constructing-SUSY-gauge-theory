import ActualOldNativeSignedStoredField432
import ActualOldNativeSignedAPPathPhase432
import ActualOldHistoryGeometricSpinPathCovariance432

/-! Original Integrand §2 authorizes Hermitian/symmetry average
of the resulting FULL kernel. Literal actual native physical
field and slot, actual signed group with projective Spin/AP
unitary whose matrix conjugation is honest. Do not average
E before inverse-square-root. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "K"=>Matrix (Slot n) (Slot n) ℂ
variable {G:Type}[Group G][Fintype G]

/-- Typed actual physical signed action. Composition of the
matrix conjugations is required, not a falsely linear Spin
lift of the signed group itself. The actual parity is the
oriented det sign. Physical signed predecessor/AP/Spin
registration comes from the actual original action, not
from abstract symmetry of an arbitrary matrix. -/
structure ActualOldPhysicalSignedKernelAverage432 (n:ℕ)(G:Type)[Group G] where
  field:G→Config n→Config n
  field_mul:∀g h U,field g (field h U)=field (g*h) U
  V:G→K
  unitLeft:∀g,star(V g)*V g=1
  unitRight:∀g,V g*star(V g)=1
  parity:G→ℂ
  parity_mul:∀g h,parity (g*h)=parity g*parity h
  parity_sq:∀g,parity g^2=1
  conj_mul:∀g h(B:K),
    (V g)*(V h*B*star(V h))*star(V g)=V (g*h)*B*star(V (g*h))

variable (S:ActualOldPhysicalSignedKernelAverage432 n G)

def actualOldPhysicalKernelForward432(g:G)(B:K):K:=
  S.parity g • (S.V g*B*star(S.V g))

def actualOldPhysicalKernelPull432(g:G)(B:K):K:=
  S.parity g • (star(S.V g)*B*S.V g)

theorem actualOldPhysicalKernelForward_comp432(g h:G)(B:K):
    actualOldPhysicalKernelForward432 S g (actualOldPhysicalKernelForward432 S h B)=
      actualOldPhysicalKernelForward432 S (g*h) B:=by
  unfold actualOldPhysicalKernelForward432
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,S.parity_mul,S.conj_mul]

theorem actualOldPhysicalKernelForwardPull432(g:G)(B:K):
    actualOldPhysicalKernelForward432 S g (actualOldPhysicalKernelPull432 S g B)=B:=by
  unfold actualOldPhysicalKernelForward432 actualOldPhysicalKernelPull432
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,←pow_two,S.parity_sq,one_smul]
  calc
    S.V g*(star(S.V g)*B*S.V g)*star(S.V g)=
      (S.V g*star(S.V g))*B*(S.V g*star(S.V g)):=by noncomm_ring
    _=B:=by simp [S.unitRight]

theorem actualOldPhysicalKernelPullForward432(g:G)(B:K):
    actualOldPhysicalKernelPull432 S g (actualOldPhysicalKernelForward432 S g B)=B:=by
  unfold actualOldPhysicalKernelForward432 actualOldPhysicalKernelPull432
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,←pow_two,S.parity_sq,one_smul]
  calc
    star(S.V g)*(S.V g*B*star(S.V g))*S.V g=
      (star(S.V g)*S.V g)*B*(star(S.V g)*S.V g):=by noncomm_ring
    _=B:=by simp [S.unitLeft]

theorem actualOldPhysicalKernelPull_shift432(g h:G)(B:K):
    actualOldPhysicalKernelPull432 S g B=
      actualOldPhysicalKernelForward432 S h (actualOldPhysicalKernelPull432 S (g*h) B):=by
  have h_inj:Function.Injective (actualOldPhysicalKernelForward432 S g):=by
    intro X Y hXY
    have he:=congrArg (actualOldPhysicalKernelPull432 S g) hXY
    simpa only [actualOldPhysicalKernelPullForward432] using he
  apply h_inj
  rw [actualOldPhysicalKernelForwardPull432,actualOldPhysicalKernelForward_comp432,
    actualOldPhysicalKernelForwardPull432]

/-- This is the resulting full SIGN kernel (not projection).
The actual primitive full H is supplied by the literal
complete binomial path bank after its convergent sum. -/
def actualOldPhysicalSignedFinalSignAverage432(H:Config n→K)(U:Config n):K:=
  ((Fintype.card G:ℂ)⁻¹) • ∑g:G,actualOldPhysicalKernelPull432 S g (H (S.field g U))

theorem actualOldPhysicalSignedFinalSignAverage_move432(H:Config n→K)(U:Config n)(h:G):
    actualOldPhysicalSignedFinalSignAverage432 S H (S.field h U)=
      actualOldPhysicalKernelForward432 S h (actualOldPhysicalSignedFinalSignAverage432 S H U):=by
  classical
  unfold actualOldPhysicalSignedFinalSignAverage432
  simp_rw [S.field_mul,actualOldPhysicalKernelPull_shift432 S _ h]
  rw [←Equiv.sum_comp (Equiv.mulRight h)
    (fun g=>actualOldPhysicalKernelForward432 S h (actualOldPhysicalKernelPull432 S g (H (S.field g U))))]
  unfold actualOldPhysicalKernelForward432
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  ext i j
  simp_rw [Matrix.smul_apply,smul_eq_mul]
  ring

/-- Exact original cap equality, not equality to an arbitrary
old unsymmetrized offcap function. The actual common cap
and physical true H covariance must hold at every signed
image of this same physical array. -/
theorem actualOldPhysicalSignedFinalSignAverage_cap432
    (Hext Hphys:Config n→K)(U:Config n)
    (hCap:∀g,Hext(S.field g U)=Hphys(S.field g U))
    (hPhys:∀g,Hphys(S.field g U)=actualOldPhysicalKernelForward432 S g (Hphys U)):
    actualOldPhysicalSignedFinalSignAverage432 S Hext U=Hphys U:=by
  unfold actualOldPhysicalSignedFinalSignAverage432
  simp_rw [hCap,hPhys,actualOldPhysicalKernelPullForward432]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_smul_cast]
  rw [smul_smul,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G:ℂ)≠0),one_smul]

end
end Step17Source.Occupied.Marked
