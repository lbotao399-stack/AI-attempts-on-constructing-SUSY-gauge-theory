import ChargeLimit.TrialSums

/-! Density for the projected adjoint inequality in both variables.
The two arguments use different topologies. Only the ket variable
is replaced by arbitrary finite complex linear combinations. -/
noncomputable section
open Paper
namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T) (B : TestFamily)

def rowGraph (w : Word) : Formal →ₗ[ℂ] (T.H × Fixed W) :=
  (T.domain.subtype.prod ((project W).toLinearMap.comp
    (T.domain.subtype.comp (reverseProduct T w)))).comp (domainEval (kinBase W))

lemma rowGraph_slot (w a b : Word) (l : Paper.Field) :
    Continuous fun f => rowGraph W w (ket (a ++ (l,f)::b)) := by
  let V := kinBase W
  have hu : Physical.Regular (fun f => vec V (a ++ (l,f)::b)) := by
    simp only [vec,product_append,product,Module.End.mul_apply]
    exact (regular_field W l _).apply (product_adj V a)
  have hv := hu.apply (product_adj V w).symm
  simp only [rowGraph,LinearMap.comp_apply,domainEval_ket,LinearMap.prod_apply]
  exact hu.continuous.prodMk ((project W).continuous.comp hv.continuous)

theorem extend_trial (w : Word) (C : ℝ)
    (ht : ∀ i : B.Trial, ‖(rowGraph W w (B.trial i)).2‖ ≤ C * ‖(rowGraph W w (B.trial i)).1‖)
    (v : Formal) : ‖(rowGraph W w v).2‖ ≤ C * ‖(rowGraph W w v).1‖ :=
  B.transfer (rowGraph W w) (rowGraph_slot W w)
    (S:={x | ‖x.2‖ ≤ C * ‖x.1‖})
    (isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)) ht v

theorem extend_row {k : ℕ} (l : Fin k → Paper.Field) (M d : ℕ)
    (ht : ∀ (f : Fin k → ↥B.letters) (i : B.Trial),
      let u := fun j => (f j).val
      fixedSquare (vacuumNumber (kinBase W)) (back (Tubes.tuple l u) (B.trial i)) ≤
        (rowCost M d u)^2 * square (vacuumNumber (kinBase W)) (B.trial i))
    (f : Fin k → Test) (v : Formal) :
    fixedSquare (vacuumNumber (kinBase W)) (back (Tubes.tuple l f) v) ≤
      (rowCost M d f)^2 * square (vacuumNumber (kinBase W)) v := by
  apply (row_iff W _ (rowCost_nonneg _ _ _) v).mpr
  let p := domainEval (kinBase W) v
  refine B.extend_tuple (fun u =>
    ‖project W (reverseProduct T (Tubes.tuple l u) p)‖ ≤ rowCost M d u * ‖(p:T.H)‖) ?_ ?_ f
  · intro u i
    obtain ⟨a,b,he⟩ := Tubes.split_slot l u i
    simp only [he]
    exact isClosed_le ((project W).continuous.comp (reverse_slot W a b (l i) p)).norm
      (((rowCost_continuous _ _).comp (continuous_const.update i continuous_id)).mul
        continuous_const)
  intro u
  exact extend_trial W B (Tubes.tuple l fun i => (u i).val) _ (fun i =>
    (row_iff W _ (rowCost_nonneg _ _ _) _).mp (ht u i)) v

end ChargeLimit.Vacua
