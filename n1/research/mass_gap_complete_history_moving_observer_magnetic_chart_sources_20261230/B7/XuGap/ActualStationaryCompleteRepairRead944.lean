import XuGap.ActualStationaryCompleteRawRead944
import XuGap.ActualRepairInstructionJoint948

/-! Actual full §7.1 raw read followed by the literal original
right-hand (118.4) one-global-instruction sample / site Haar frames /
continuous priorities on this lattice. Keep each law's complete
record in one observer; never remove the tree or a priority it reads.
If a coefficient reads two lattices the actual independent auxiliary
draws are appended on their distinct lattices, sharing all same-lattice
reads. This is not the signed interacting distribution by itself. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteRepairRead944
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948

variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]
variable {K:Type*}[Fintype K] {S O:Type*} {y:ℝ}
variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]

def completeRepairRead
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (len:C→ℕ)
    (F:O→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→ℂ)(x:S):ℂ:=
  D.read (fun o=>repairAuxRead len (F o)) x

theorem complete_repair_read_unit [Nonempty G]
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (hy:0≤y)(len:C→ℕ)(h:∀ c,cycleTotal (len c)≠0)(x:S):
    completeRepairRead (Aux:=Aux) (G:=G) (X:=X) D len (fun _ _ _ _ _=>1) x=1:=by
  unfold completeRepairRead
  simp_rw [repair_aux_unit (Aux:=Aux) (G:=G) (X:=X) len h]
  exact complete_raw_unit D hy x

end XuGap.ActualStationaryCompleteRepairRead944
end
#print axioms XuGap.ActualStationaryCompleteRepairRead944.complete_repair_read_unit
