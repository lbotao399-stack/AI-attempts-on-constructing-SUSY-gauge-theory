import ChargeLimit.TrialRows

/-! Countably many finite witnesses for the exact uniform boundedness
criterion. Both sides are finite combinations of moments. -/
noncomputable section
open Paper
namespace ChargeLimit.GNS
open Physical Ordered
variable {k : ℕ} (B : TestFamily)

abbrev RowInput (k : ℕ) := (Fin k → ↥B.letters) × B.Trial

theorem row_countable : Countable (Σ k, (Fin k → Paper.Field) × RowInput B k) := by
  letI := B.countable_letters.to_subtype
  unfold RowInput TestFamily.Trial
  infer_instance

def residual (l : Fin k → Paper.Field) (M d : ℕ) (u : RowInput B k)
    (n j : ℕ) (m : Word → ℂ) : ℝ :=
  let f := fun i => (u.1 i).val
  let v := B.trial u.2
  square m (sweep (back (Tubes.tuple l f) v) n j) - (rowCost M d f)^2 * square m v

def CountedVacuum (m : Word → ℂ) : Prop :=
  ∀ {k : ℕ} (l : Fin k → Paper.Field), ∃ M d : ℕ,
    ∀ (u : RowInput B k) (r : ℕ), ∃ n j : ℕ, residual B l M d u n j m < node r

variable {m : Word → ℂ} (h : LocalMoments m)
include h

theorem residual_iff (l : Fin k → Paper.Field) (M d : ℕ) (u : RowInput B k) :
    (∀ r : ℕ, ∃ n j : ℕ, residual B l M d u n j m < node r) ↔
    let f := fun i => (u.1 i).val
    let v := B.trial u.2
    fixedSquare m (back (Tubes.tuple l f) v) ≤ (rowCost M d f)^2 * square m v := by
  dsimp only [residual]
  rw [h.sweep_iff]
  simp only [sub_lt_iff_lt_add',add_comm]

theorem counted_vacuum_iff : CountedVacuum B m ↔ VacuumBounds m := by
  constructor
  · intro ht w
    let l := fun i => (w.get i).1
    let f := fun i => (w.get i).2
    obtain ⟨M,d,hc⟩ := ht l
    have ha (u : RowInput B w.length) := (residual_iff B h l M d u).mp (hc u)
    refine ⟨_,rowCost_nonneg M d f,fun v => ?_⟩
    obtain ⟨T,W,_,he⟩ := h.cyclic
    rw [← he] at ha ⊢
    have hb := Vacua.extend_row W B l M d (fun u i => ha (u,i)) f v
    simpa only [l,f,Tubes.tuple,Prod.mk.eta,List.ofFn_get] using hb
  intro hv k l
  obtain ⟨M,d,hb⟩ := h.calibrate hv l
  exact ⟨M,d,fun u => (residual_iff B h l M d u).mpr (hb _ _)⟩

end ChargeLimit.GNS
