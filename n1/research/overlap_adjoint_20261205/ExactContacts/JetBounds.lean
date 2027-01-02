import ExactContacts.JetGenerators

/-! # The periodic estimate on the actual independent fields -/

noncomputable section
open Filter Module GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi TotalJets
namespace ExactContacts.Jet

def bounded : Submodule ℂ Readings where
  carrier := {F | ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F i N‖ ≤ C}
  zero_mem' := ⟨0,.of_forall fun _ => .of_forall fun _ => by simp⟩
  add_mem' := by
    rintro F G ⟨C,u⟩ ⟨D,v⟩
    refine ⟨C+D,?_⟩
    filter_upwards [u,v] with i h k
    filter_upwards [h,k] with N m n
    exact (norm_add_le (F i N) (G i N)).trans (add_le_add m n)
  smul_mem' := by
    rintro c F ⟨C,u⟩
    refine ⟨‖c‖ * C,u.mono fun i h => h.mono fun N a => ?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left a (norm_nonneg _)

def convergent (p q : ℕ → ℕ) : Submodule ℂ Readings where
  carrier := {F | ∃ c, IterLim (fun i N => F (p i) (q N)) c}
  zero_mem' := ⟨0,iterLim_const _⟩
  add_mem' := by
    rintro F G ⟨c,u⟩ ⟨d,v⟩
    exact ⟨c+d,u.add v⟩
  smul_mem' := by
    rintro c F ⟨d,u⟩
    exact ⟨c*d,u.mul_left c⟩

variable {P : Programme} {X : Auxiliary P}

theorem bounded_iff (r : Regular X.R0) :
    PeriodicTests.Pointwise X ↔ admits X bounded :=
  ⟨fun h w _ s => h w s,all_words r⟩

theorem convergent_iff (r : Regular X.R0) (p q : ℕ → ℕ) :
    (∀ w, SepP X.d (tests w) → ∃ c, IterLim (fun i N => X.corr (p i) (q N) w) c) ↔
      admits X (convergent p q) :=
  ⟨fun h w _ s => h w s,all_words r⟩

end ExactContacts.Jet
