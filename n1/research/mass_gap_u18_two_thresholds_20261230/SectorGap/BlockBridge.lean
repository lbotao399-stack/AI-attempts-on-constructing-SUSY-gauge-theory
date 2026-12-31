import SectorGap.BlockWords
import LatticeDag.OneMap

/-!
# A sufficient support condition at every dimension

Each pair of fermion letters in a term must admit a common block
order. The order may depend on the pair. No estimate for the difference
of the normalized expectations is assumed.
-/

noncomputable section
open GoT LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit Filter
open LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Wick

def aligned : Letter → Letter → Prop
  | .gluino ds _, .gluino es _ => Blocks.Common ds es
  | _, _ => True

def Grouped (l : List Factor) : Prop := l.Pairwise (fun p q => aligned p.1 q.1)

def groupedSpace := Submodule.span ℂ {Q | ∃ l, Grouped l ∧ Q = word l}

theorem group_allowed {l : List Factor} (h : Grouped l) {n : ℕ} (u : wordWeight l < n) :
    Allowed n l := by
  refine List.Pairwise.imp_of_mem ?_ h
  rintro ⟨p,a⟩ ⟨q,b⟩ hp hq d
  have c := letter_bound hp
  have e := letter_bound hq
  rcases p with ⟨ds,μ,ν⟩|⟨ds,α⟩
  · exact trivial
  rcases q with ⟨es,μ,ν⟩|⟨es,β⟩
  · exact trivial
  simp only [Letter.weight] at c e
  exact ⟨d,by omega⟩

theorem outside {P : Raw} (h : P ∈ groupedSpace) {l : List Factor} (d : ¬ Grouped l) :
    coeffL l P = 0 := by
  unfold groupedSpace at h
  induction h using Submodule.span_induction with
  | mem Q k =>
    obtain ⟨u,e,rfl⟩ := k
    exact (coeff_word l u).trans (if_neg fun z : u = l => d (z ▸ e))
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add,ha,hb,zero_add]
  | smul c a _ ha => rw [map_smul,ha,smul_zero]

theorem allowed_fine {P : Raw} {k n : ℕ} (h : P ∈ groupedSpace)
    (b : P ∈ rawDim k) (u : k < n) : P ∈ allowedSpace n := by
  rw [expand_raw b]
  refine Submodule.sum_mem _ fun l hl => ?_
  by_cases d : Grouped l
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨l,group_allowed d (lt_of_le_of_lt ((in_roster _ _).mp hl) u),rfl⟩)
  rw [outside h d,zero_smul]
  exact zero_mem _

variable {tr : Trajectory} (R : Renormalization tr) (G : Set Label)

/-- Only eventual membership, separately for each label at each period. -/
def Support : Prop := ∀ i, ∀ V ∈ G, ∀ᶠ N in atTop, ∀ γ, R.ren i N V γ ∈ groupedSpace

theorem allowed_at (s : Support R G) (i : ℕ) (V : Label) (h : V ∈ G) :
    ∀ᶠ N in atTop, ∀ γ, R.ren i N V γ ∈ allowedSpace (tr.size i N) := by
  obtain ⟨k,b⟩ := OneMap.exists_dim V
  filter_upwards [s i V h,(tr.sites_unbounded i).eventually_ge_atTop (k+1)] with N a u
  have d : k+1 ≤ tr.size i N := by exact_mod_cast u
  exact fun γ => allowed_fine (a γ) (R.ren_dim i N k V b γ).1 (by omega)

theorem exact_words (s : Support R G) (i : ℕ) (F : Finset Label) (g : ∀ V ∈ F, V ∈ G) :
    ∀ᶠ N in atTop, ∀ w : Word, (∀ p ∈ w, p.1 ∈ F) →
      LatticeGap.Xi.corrA R i N w = corrAO (transform R) i N w := by
  have all : ∀ᶠ N in atTop, ∀ V ∈ F, ∀ γ, R.ren i N V γ ∈ allowedSpace (tr.size i N) :=
    (eventually_all_finset F).mpr fun V h => allowed_at R G s i V (g V h)
  exact all.mono fun N k w h => correlations R i N w fun p hp => k p.1 (h p hp)

theorem bridge (s : Support R G) :
    ContactIsLower G R (scalar R) (transform R) (meanO (transform R)) := by
  refine ⟨fun _ => 0,Eventually.of_forall fun i F n δ M η g _ he => ?_⟩
  refine (exact_words R G s i F g).mono fun N hn w hw => ?_
  change ‖LatticeGap.Xi.corrA R i N w - corrAO (transform R) i N w‖ ≤ η
  rw [hn w hw.label,sub_self,norm_zero]
  exact he.le

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.group_allowed
#print axioms SectorGap.LocalOrder.Wick.allowed_fine
#print axioms SectorGap.LocalOrder.Wick.allowed_at
#print axioms SectorGap.LocalOrder.Wick.exact_words
#print axioms SectorGap.LocalOrder.Wick.bridge
