import ExactContacts.JetTurns

/-! # Compatibility with every coefficientwise linear operation -/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
open LatticeCharacter Recon.Quarter OrderedIndex TotalJets TensorJets
namespace ExactContacts.Jet

def Acts (A : ℕ → ℕ → Module.End ℂ Raw) (F G : Fam) : Prop :=
  ∀ i N γ, A i N (F i N γ) = G i N γ

variable {A : ℕ → ℕ → Module.End ℂ Raw} {F G : Fam}

theorem acts_shift (h : Acts A F G) (μ : Fin 4) : Acts A (S μ F) (S μ G) := by
  intro i N γ
  change A i N (((-1:ℂ) • push μ F i N) γ) = ((-1:ℂ) • push μ G i N) γ
  rw [Finsupp.smul_apply,Finsupp.smul_apply,map_smul]
  by_cases t : γ ∈ Set.range (put μ)
  · obtain ⟨δ,rfl⟩ := t
    rw [push_at,push_at,h i N δ]
  rw [push_miss F i N t,push_miss G i N t,map_zero]

theorem acts_spread (h : Acts A F G) (i N : ℕ) (γ : Directions) :
    A i N (spread (F i N) γ) = spread (G i N) γ := by
  rw [spread_apply,spread_apply,map_smul,h i N _]

variable {tr : Trajectory} {R T : Renormalization tr}

theorem transfer (h : Compatible R) (t : ∀ V, Acts A (fam R V) (fam T V)) :
    Compatible T := by
  intro μ V
  have e := acts_shift (t V) μ
  rw [← h] at e
  exact funext fun i => funext fun N => Finsupp.ext fun γ =>
    (t _ _ _ _).symm.trans (e i N γ)

theorem compatible_chosen (h : Compatible R) : Compatible (chosen R) :=
  transfer (A:=fun _ _ => chooseRows) h (fun _ _ _ _ => rfl)

theorem compatible_screened (m : ℕ → ℕ → ℕ) (h : Compatible R) : Compatible (screened m R) :=
  transfer (A:=fun i N => screen (m i N)) h (fun _ _ _ _ => rfl)

theorem compatible_ordinary (h : Compatible R) : Compatible (ordinary R) :=
  transfer (A:=fun _ N => plainAt (tr.a N)) h (fun V i N γ => (ordinary_row R i N V γ).symm)

variable (J : ℕ → Renormalization tr) (b : Seeds J)

theorem completion_aligned (p : ∀ n, Aligned (J n)) : Aligned (completion J b) := by
  let A : ℕ → ℕ → Module.End ℂ Raw := fun _ _ => rawQuarter.toLinearMap
  let M := fam (completion J b)
  suffices ∀ V, Acts A (M V) (M (lQuarter V)) from fun i N V γ => this V i N γ
  refine propagate (C := fun V => Acts A (M V) (M (lQuarter V))) ?_ ?_ ?_ ?_ ?_
  · intro i N γ; simp
  · intro V W v w i N γ
    simp only [map_add,Pi.add_apply,Finsupp.add_apply,v i N γ,w i N γ]
  · intro c V v i N γ
    simp only [map_smul,Pi.smul_apply,Finsupp.smul_apply,v i N γ]
  · intro n V v
    unfold M
    rw [at_origin J b v,at_origin J b (fresh_phase v)]
    exact fun _ _ _ => packed_aligned (p _) _ _ _ _
  intro μ V v
  unfold M
  rw [D_phase,(extension J b).1 μ V,(extension J b).1]
  exact acts_shift v μ

end ExactContacts.Jet
