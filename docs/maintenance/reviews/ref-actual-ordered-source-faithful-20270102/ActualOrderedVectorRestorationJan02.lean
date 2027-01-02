import Cutoff.Ordered
import ActualOrderedSourceFaithfulJan02

/-! Literal whole-owner action equality on the actual filled physical state;
source candidate based on author-compiled #3125 ordered_flow and original
Paper.Average. No inverse Pfaffian or equal-rank premise. -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace
open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber

private lemma gaussian_add_literal {N : ℕ+} (M K : FieldOp N) :
    gaussian (M+K)=gaussian M*gaussian K := by
  change grassExp (form (M+K)) = grassExp (form M)*grassExp (form K)
  rw [form_add,exp_add (form_even _) (form_even _) (form_body _) (form_body _)]

private lemma gaussian_comm_literal {N : ℕ+} (M : FieldOp N) (O : Grassmann N) :
    O * gaussian M = gaussian M * O := by
  have h : gaussian M ∈ Central (Component N) := by
    change grassExp (form M) ∈ _
    exact exp_central (form_even _)
  exact Subalgebra.mem_center_iff.mp h O

variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
include a

theorem orderedVectorRestorationJan02 (k : Lattice (CSide m B))
    (U V : GaugeField (Domain m B))
    (hU : Regular (fermionLinks U)) (hV : Regular (fermionLinks V)) :
    let pair := fun W : GaugeField (Domain m B) => onSpin chargeConj * overlap k (fermionLinks W)
    acts (orderedAction k (gaussian (pair U-pair V))) (changeM P (configuration _ V) M) =
      changeM P (configuration _ U) M := by
  intro pair
  apply sub_eq_zero.mp
  apply orderedSource_separatesJan02 k
  intro O
  let F := gaussian (pair U-pair V)
  have hA : gaussian (pair V)*F=gaussian (pair U) := by
    unfold F
    rw [← gaussian_add_literal]
    congr 1
    abel
  have hR : beamZ (CSide m B)
      (acts (orderedAction k O) (acts (orderedAction k F) (changeM P (configuration _ V) M))) =
      beamZ (CSide m B) (acts (orderedAction k O) (changeM P (configuration _ U) M)) := by
    apply mul_right_cancel₀ (mass_ne (N:=CSide m B))
    rw [← act_mul,← map_mul,← ordered_flow P M a k V hV (O*F),
      ← ordered_flow P M a k U hU O]
    change berezin (gaussian (pair V)*(O*F)) = berezin (gaussian (pair U)*O)
    rw [gaussian_comm_literal (pair U-pair V) O,← mul_assoc,hA]
  change beamZ (CSide m B)
      (acts (orderedAction k O)
        (acts (orderedAction k F) (changeM P (configuration _ V) M) -
          changeM P (configuration _ U) M))=0
  rw [map_sub,beamZ,inner_sub_right]
  exact sub_eq_zero.mpr hR

end Paper.CutComparison
end
