import ExactContacts.JetNull
import FieldBasis.Extension

/-!
# Bounds and limits from words of independent labels

A derivative is moved to the test in its own slot. Neither the order
of the spectators nor any of their supports has to be changed.
-/

noncomputable section
open Filter Module GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi TotalJets
namespace ExactContacts.Jet

variable {P : Programme} {X : Auxiliary P}

def RowsOnly (w : Xi.Word Label) :=
  ∀ p ∈ w, FieldBasis.elementary old p.1

theorem extend_rows {u : Xi.Word Label} (a : RowsOnly u) {V : Label}
    (b : FieldBasis.elementary old V) (f : Test) : RowsOnly (u ++ [(V,f)]) := by
  intro p h
  rcases List.mem_append.mp h with m|m
  · exact a _ m
  obtain rfl := List.mem_singleton.mp m
  exact b

abbrev Readings := ℕ → ℕ → ℂ

def admits (X : Auxiliary P) (L : Submodule ℂ Readings) : Prop :=
  ∀ w, RowsOnly w → SepP X.d (tests w) → (fun i N => X.corr i N w) ∈ L

theorem all_words {L : Submodule ℂ Readings} (r : Regular X.R0) (p : admits X L) :
    ∀ w, SepP X.d (tests w) → (fun i N => X.corr i N w) ∈ L := by
  suffices ∀ w u, RowsOnly u → SepP X.d (tests (u ++ w)) →
      (fun i N => X.corr i N (u ++ w)) ∈ L from
    fun w h => by
      have C := this w [] (by simp [RowsOnly]) (by rw [List.nil_append]; exact h)
      simpa only [List.nil_append] using C
  intro w
  induction w with
  | nil => intro u a h; simp only [List.append_nil] at *; exact p _ a h
  | cons v w ih =>
    obtain ⟨V,f⟩ := v
    intro u a
    let C (W : Label) := ∀ g : Test, SepP X.d (tests (u ++ (W,g) :: w)) →
      (fun i N => small X i N u w g W) ∈ L
    suffices C V from this f
    refine FieldBasis.elementary_induction split ?_ ?_ ?_ ?_ ?_ _
    · intro W b g h
      simpa only [List.append_assoc,List.singleton_append] using
        ih _ (extend_rows a b g) (by simpa only [List.append_assoc,List.singleton_append] using h)
    · intro g _
      simp only [map_zero]
      exact L.zero_mem
    · intro U W b c g h
      simp only [map_add]
      exact L.add_mem (b g (sepP_shrink (Set.Subset.refl _) h))
        (c g (sepP_shrink (Set.Subset.refl _) h))
    · intro c U b g h
      simp only [map_smul]
      exact L.smul_mem c (b g (sepP_shrink (Set.Subset.refl _) h))
    intro μ U b g h
    have d := L.neg_mem (b (partialT μ g) (sepP_shrink (tsupport_partialT μ g) h))
    exact (show (fun i N => small X i N u w g (D μ U)) =
        -(fun i N => small X i N u w (partialT μ g) U) from funext fun i =>
          funext fun N => corr_der i N r μ U g u w) ▸ d

end ExactContacts.Jet
