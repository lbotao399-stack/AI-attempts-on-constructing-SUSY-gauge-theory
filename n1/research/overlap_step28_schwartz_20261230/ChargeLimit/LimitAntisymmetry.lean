import ChargeLimit.IndependentConstruction

/-! Antisymmetry on all boundary words is automatic on the reduced
lattice scheme. This includes diagonal components and arbitrary
spectators on either side. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Coordinates
open Physical Ordered Tubes Reconstruction GNS
variable {k : ℕ} {L : Regulators}

theorem canonical_tuple (hc : L.Converges) (he : Envelope L.table) (hn : shrink L = L)
    (l : Fin k → Paper.Field) (f : Fin k → Test) :
    L.table.moment (tuple l f) = coeff l * L.table.moment (tuple (primary l) f) := by
  refine (moment_relation he he (coeff_factor l)).mp (fun g hg => ?_) f
  apply tendsto_nhds_unique (hc.limit l g hg)
  apply ((hc.limit (primary l) g hg).const_mul (coeff l)).congr'
  exact Eventually.of_forall fun m => by
    dsimp only
    rw [← shrink_reading,hn]

def signWord (w : Word) := (w.map fun e => orient e.1).prod
def reducedWord (w : Word) : Word := w.map fun e => ((pick e.1).val,e.2)

lemma sign_tuple (l : Fin k → Paper.Field) (f : Fin k → Test) :
    signWord (tuple l f) = coeff l := by
  induction k with
  | zero => simp [tuple,signWord,coeff]
  | succ k ih =>
    have ht := ih (fun i => l i.succ) (fun i => f i.succ)
    simp only [signWord,tuple,coeff] at ht ⊢
    rw [List.ofFn_succ,List.map_cons,List.prod_cons,Fin.prod_univ_succ,ht]

theorem canonical_word (hc : L.Converges) (he : Envelope L.table) (hn : shrink L = L)
    (w : Word) : L.table.moment w = signWord w * L.table.moment (reducedWord w) := by
  have h (l : Fin w.length → Paper.Field) (f : Fin w.length → Test) :
      L.table.moment (tuple l f) =
      signWord (tuple l f) * L.table.moment (reducedWord (tuple l f)) := by
    rw [sign_tuple,canonical_tuple hc he hn l f]
    simp only [tuple,reducedWord,primary,List.map_ofFn,Function.comp_def]
  simpa only [tuple,Prod.mk.eta,List.ofFn_get] using
    h (fun i => (w.get i).1) (fun i => (w.get i).2)

lemma orient_flip (i j α : Fin 4) :
    orient (.strength i j α) = -orient (.strength j i α) ∧
      pick (.strength i j α) = pick (.strength j i α) := by
  rcases lt_trichotomy i j with h|h|h
  · simp [orient,pick,h,not_lt_of_ge h.le]
  · subst j
    simp [orient]
  simp [orient,pick,h,not_lt_of_ge h.le]

lemma antisymmetric_word (hc : L.Converges) (he : Envelope L.table) (hn : shrink L = L)
    (i j α : Fin 4) (f : Test) (u v : Word) :
    L.table.moment (u ++ (.strength i j α,f)::v) =
      -L.table.moment (u ++ (.strength j i α,f)::v) := by
  conv => lhs; rw [canonical_word hc he hn]
  conv => rhs; rw [canonical_word hc he hn]
  simp [signWord,reducedWord,(orient_flip i j α).1,(orient_flip i j α).2]

theorem canonical_antisymmetric (hc : L.Converges) (he : Envelope L.table) (hn : shrink L = L)
    (i j α : Fin 4) (f : Test) (u v : Word) :
    entry L.table.moment u ((.strength i j α,f)::v) =
      -entry L.table.moment u ((.strength j i α,f)::v) := by
  suffices ∀ t : Word, entry L.table.moment u (t ++ (.strength i j α,f)::v) =
      -entry L.table.moment u (t ++ (.strength j i α,f)::v) from this []
  induction u with
  | nil => exact fun t => antisymmetric_word hc he hn _ _ _ _ t _
  | cons e u ih =>
    rcases e with ⟨l,g⟩
    intro t
    simp only [entry,← Finset.sum_neg_distrib,← mul_neg]
    exact Finset.sum_congr rfl fun a _ => congrArg _ (ih ((a,mirror g)::t))

end ChargeLimit.Coordinates
