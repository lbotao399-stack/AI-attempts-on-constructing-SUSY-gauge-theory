import OriginalFields.Products

/-! Moving ordinary words by an integral number of time steps. -/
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

theorem step_ordinary (R : Renormalization tr) (N : ℕ) (d : ℤ) (h : box tr i w)
    (g : box tr i (stepWord (latticeVec tr N (ray d)) w)) (U : Config (tr.size i N)) :
    plainProduct R i N (stepWord (latticeVec tr N (ray d)) w) U =
    (TimeForms.roll _ d).sub (plainProduct R i N w ((TimeForms.roll _ d).cfg U)) := by
  induction w with
  | nil => simp [plainProduct,stepWord]
  | cons p w ih =>
    have hf := h p (by simp)
    have hg := box_step g p (by simp)
    have sw : box tr i (stepWord (latticeVec tr N (ray d)) w) :=
      fun x hx => g x (List.mem_cons_of_mem _ hx)
    specialize ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) sw
    simp only [plainProduct,stepWord,List.map_cons,List.prod_cons,Pi.mul_apply,map_mul] at ih ⊢
    rw [ih]
    congr 1
    simp only [shiftM,Renormalization.field, map_sub,AlgHom.commutes,TimeForms.roll]
    rw [mean_translate R i N p.1 _ (fun x => rfl) hf hg,smear_translate R i N p.1 _ (fun x => rfl) hf hg U]

theorem move_ordinary (R : Renormalization tr) {t : ℝ} (h : fits tr N t)
    (a : box tr i w) (b : box tr i (pushed t w)) :
    Xi.corrA R i N (pushed t w) = Xi.corrA R i N w := by
  obtain ⟨d,rfl⟩ := h
  unfold pushed at *
  rw [← vec_ray] at b ⊢
  have t := step_ordinary R N d a b
  rw [plain_read,plain_read,← (TimeForms.roll _ d).expect_move _ _ (plainProduct R i N w)]
  exact congrArg (expect _ _) (funext t)

#print axioms OriginalFields.step_ordinary
#print axioms OriginalFields.move_ordinary

end OriginalFields
end
