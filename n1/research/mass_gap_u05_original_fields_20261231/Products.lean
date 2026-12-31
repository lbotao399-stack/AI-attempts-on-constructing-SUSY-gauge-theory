import TimeForms.Result
import StripBound.Operator

/-! Products of ordinary fields with exact mean subtraction. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

def plainProduct (R : Renormalization tr) (i N : ℕ) (w : Word) :=
  (w.map fun p => R.field i N p.1 p.2).prod

theorem plain_good (R : Renormalization tr) (i N : ℕ) (w : Word) :
    plainProduct R i N w ∈ Compact.Good (tr.size i N) := by
  refine good_list _ ?_
  intro P h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact good_field R i N _ _

theorem plain_read (R : Renormalization tr) (i N : ℕ) (w : Word) :
    Xi.corrA R i N w = expect (tr.β i N) (tr.m i N) (plainProduct R i N w) := by
  unfold Xi.corrA plainProduct
  congr 1
  funext U
  refine Eq.trans ?_ (map_list_prod
    (Pi.evalRingHom (fun _ : Config (tr.size i N) => Obs (tr.size i N)) U) _).symm
  rw [List.map_map]
  rfl

theorem plain_at (R : Renormalization tr) (i N : ℕ) (u v : Word) (x : Label) (φ : Test) :
    plainProduct R i N (u ++ (x,φ) :: v) =
      plainProduct R i N u * (R.field i N x φ * plainProduct R i N v) := by
  simp only [plainProduct,List.map_append,List.map_cons,List.prod_append,List.prod_cons]

theorem plain_corr_add (R : Renormalization tr) (i N : ℕ) (u v : Word) (x y : Label) (φ : Test) :
    Xi.corrA R i N (u ++ (x+y,φ) :: v) =
      Xi.corrA R i N (u ++ (x,φ) :: v) + Xi.corrA R i N (u ++ (y,φ) :: v) := by
  simp only [plain_read,plain_at,field_add_left,add_mul,mul_add]
  exact expect_add _ _
    (good_mul (plain_good _ _ _ _) (good_mul (good_field _ _ _ _ _) (plain_good _ _ _ _)))
    (good_mul (plain_good _ _ _ _) (good_mul (good_field _ _ _ _ _) (plain_good _ _ _ _)))

theorem plain_corr_smul (R : Renormalization tr) (i N : ℕ) (u v : Word) (c : ℂ)
    (x : Label) (φ : Test) :
    Xi.corrA R i N (u ++ (c • x,φ) :: v) = c * Xi.corrA R i N (u ++ (x,φ) :: v) := by
  simp only [plain_read,plain_at,field_smul_left,smul_mul_assoc,mul_smul_comm,expect_smul]

#print axioms OriginalFields.plainProduct
#print axioms OriginalFields.plain_good
#print axioms OriginalFields.plain_read
#print axioms OriginalFields.plain_at
#print axioms OriginalFields.plain_corr_add
#print axioms OriginalFields.plain_corr_smul

end OriginalFields
end
