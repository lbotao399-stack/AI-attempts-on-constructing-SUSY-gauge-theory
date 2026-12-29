import XuGap.ActualStationaryReflectedGraphRegistration948
import XuGap.ActualStationaryCompleteBudgetRead948

/-! Push the literal original physical countable marked coefficient
roster to native full coordinates. Keep each original mark and
label, transform endpoint spin phases exactly, and preserve the
complete intrinsic-radius budget without a new cost or G. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedRoster948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteFamilyBudget948 XuGap.ActualStationaryCompleteRadius948
open XuGap.NativeStationaryInheritanceWeight947
variable {n:ℕ} [NeZero n] {M L:Type*} {k:ℕ}

def pushFamily (A:Family (Slot n) M L k):Family (FullIndex n) M L k where
  coefficient a b l:=star (spinPhase ((nativeSlot n).symm a).2.1)*
    A.coefficient ((nativeSlot n).symm a) ((nativeSlot n).symm b) l*
    spinPhase ((nativeSlot n).symm b).2.1
  marks a b l:=A.marks ((nativeSlot n).symm a) ((nativeSlot n).symm b) l
  degree a b l:=A.degree ((nativeSlot n).symm a) ((nativeSlot n).symm b) l

theorem pushFamily_eval (A:Family (Slot n) M L k) (u:M→ℂ) (a b:FullIndex n) (l:L):
    eval u ((pushFamily A).coefficient a b l) ((pushFamily A).marks a b l)=
    star (spinPhase ((nativeSlot n).symm a).2.1)*
    eval u (A.coefficient ((nativeSlot n).symm a) ((nativeSlot n).symm b) l)
      (A.marks ((nativeSlot n).symm a) ((nativeSlot n).symm b) l)*
    spinPhase ((nativeSlot n).symm b).2.1 := by
  unfold eval pushFamily
  ring

theorem pushFamily_read (A:Family (Slot n) M L k) (u:M→ℂ):
    (pushFamily A).read u=pushMatrix (A.read u) := by
  ext a b
  unfold Family.read
  simp_rw [pushFamily_eval,tsum_mul_right,tsum_mul_left]
  rfl

theorem pushFamily_abs_read (A:Family (Slot n) M L k) (u:M→ℂ) (h:A.absRead u):
    (pushFamily A).absRead u := by
  intro a b
  simpa only [pushFamily_eval,norm_mul,norm_star,phase_norm,one_mul,mul_one] using
    h ((nativeSlot n).symm a) ((nativeSlot n).symm b)

def nd (d:Slot n→Slot n→ℝ):FullIndex n→FullIndex n→ℝ:=
  fun a b=>d ((nativeSlot n).symm a) ((nativeSlot n).symm b)
def nρ (ρ:Slot n→M→ℝ):FullIndex n→M→ℝ:=
  fun a m=>ρ ((nativeSlot n).symm a) m

theorem pushFamily_cost (A:Family (Slot n) M L k)
    (d:Slot n→Slot n→ℝ) (ρ:Slot n→M→ℝ) (a:ℝ) (i j:FullIndex n) (l:L):
    cost (pushFamily A) (nd d) (nρ ρ) a i j l=
    cost A d ρ a ((nativeSlot n).symm i) ((nativeSlot n).symm j) l := by
  unfold cost pushFamily completeRadius nd nρ
  simp [norm_mul,phase_norm]

theorem pushFamily_budget (A:Family (Slot n) M L k)
    (d:Slot n→Slot n→ℝ) (ρ:Slot n→M→ℝ) (a C:ℝ) (h:budget A d ρ a C):
    budget (pushFamily A) (nd d) (nρ ρ) a C := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have he:cost (pushFamily A) (nd d) (nρ ρ) a i j=cost A d ρ a ((nativeSlot n).symm i) ((nativeSlot n).symm j):=
      funext (pushFamily_cost A d ρ a i j)
    rw [he]
    exact h.1 _ _
  · intro i
    simp_rw [pushFamily_cost]
    exact (Equiv.sum_comp (nativeSlot n).symm (fun y:Slot n=>∑' l,cost A d ρ a ((nativeSlot n).symm i) y l)).trans_le (h.2.1 _)
  · intro j
    simp_rw [pushFamily_cost]
    exact (Equiv.sum_comp (nativeSlot n).symm (fun x:Slot n=>∑' l,cost A d ρ a x ((nativeSlot n).symm j) l)).trans_le (h.2.2 _)

end XuGap.ActualStationaryReflectedRoster948
end
#print axioms XuGap.ActualStationaryReflectedRoster948.pushFamily_eval
#print axioms XuGap.ActualStationaryReflectedRoster948.pushFamily_read
#print axioms XuGap.ActualStationaryReflectedRoster948.pushFamily_abs_read
#print axioms XuGap.ActualStationaryReflectedRoster948.pushFamily_cost
#print axioms XuGap.ActualStationaryReflectedRoster948.pushFamily_budget
