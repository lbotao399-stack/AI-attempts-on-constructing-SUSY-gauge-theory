import SectorGap.FitSupports

/-!
# Spectators in the two geometries

A spectator includes a compact set of centers. Its constants may
depend on that entire set and on the spectator word. They cannot
depend on the center chosen in it.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap.Xi LatticeDag.Xi

inductive Law where
  | A
  | P

def Law.sep (d : ℝ) (l : List Test) : Law → Prop
  | .A => SepA l
  | .P => SepP d l

def Law.region (d : ℝ) : Law → Set E4
  | .A => Set.univ
  | .P => cube d

def Law.excluded (d : ℝ) : Law → Set E4
  | .A => {0}
  | .P => periods d

variable {d : ℝ} {g : Law} {l : List Test} {K : Set E4}

def Law.clear (g : Law) (d : ℝ) (l : List Test) (K : Set E4) : Prop :=
  K ⊆ g.region d ∧ ∀ f ∈ l, ∀ x ∈ K, ∀ y ∈ tsupport f, x - y ∉ g.excluded d

theorem clear_A : Law.A.clear d l K ↔ ∀ f ∈ l, Disjoint K (tsupport f) := by
  simp only [Law.clear,Law.region,Law.excluded,Set.subset_univ,true_and,
    Set.mem_singleton_iff,sub_eq_zero]
  exact ⟨fun h f hf => Set.disjoint_left.mpr fun x hx hy => h f hf x hx x hy rfl,
    fun h f hf x hx y hy e => Set.disjoint_left.mp (h f hf) hx (e.symm ▸ hy)⟩

theorem clear_P : Law.P.clear d l K ↔ K ⊆ cube d ∧
    ∀ f ∈ l, ∀ x ∈ K, ∀ y ∈ tsupport f, Apart d x y := by
  simp only [Law.clear,Law.region,Law.excluded,apart_iff]

theorem front {f : Test} :
    g.sep d (f :: l) ↔ g.sep d l ∧ HasCompactSupport f ∧ g.clear d l (tsupport f) := by
  cases g with
  | A =>
    simp only [Law.sep,SepA,clear_A,List.pairwise_cons,List.forall_mem_cons]
    tauto
  | P =>
    simp only [Law.sep,SepP,clear_P,List.pairwise_cons,List.forall_mem_cons]
    tauto

theorem sep_compact (h : g.sep d l) : ∀ f ∈ l, HasCompactSupport f := by
  cases g with
  | A => exact h.1
  | P => exact fun f hf => (h.1 f hf).1

theorem shrink_clear (hd : 0 < d) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ j, 0 < r j)
    {χ : Test} (hc : HasCompactSupport χ) (hK : IsCompact K)
    (sep : g.sep d l) (ok : g.clear d l K) :
    ∀ᶠ j in atTop, ∀ z ∈ K, ∀ h : Test, Scaled (r j) z χ h → g.clear d l (tsupport h) := by
  have ho : IsOpen (g.region d) := by
    cases g with
    | A => exact isOpen_univ
    | P => exact cube_open d
  have closed : IsClosed (g.excluded d) := by
    cases g with
    | A => exact isClosed_singleton
    | P => exact periods_closed hd
  let b (p : ℝ × E4 × E4 × E4) := p.2.1 + p.1 • p.2.2.1 - p.2.2.2
  have cb : Continuous b := by unfold b; fun_prop
  have all : ∀ᶠ j in atTop, ∀ f ∈ l, ∀ z ∈ K, ∀ u ∈ tsupport χ, ∀ y ∈ tsupport f,
      z + r j • u - y ∉ g.excluded d := by
    apply (eventually_all_finite (I := {f | f ∈ l}) l.finite_toSet).mpr
    intro f hf
    have cf := sep_compact sep f hf
    have tiny := uniform (hK.prod (hc.isCompact.prod cf.isCompact))
      (closed.isOpen_compl.preimage cb) (fun p a => by
        change p.1 + (0 : ℝ) • p.2.1 - p.2.2 ∉ g.excluded d
        rw [zero_smul,add_zero]
        exact ok.2 f hf _ a.1 _ a.2.2) hr
    exact tiny.mono fun j hj z hz u hu y hy => hj (z,u,y) ⟨hz,hu,hy⟩
  filter_upwards [inside hr hp hc hK ho ok.1,all] with j hj each z hz h e
  refine ⟨hj z hz h e, fun f hf x hx y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := locate (hp j) e hx
  exact each f hf z hz u hu y hy

structure Scene (L : Type) (d : ℝ) where
  law : Law
  l : Word L
  K : Set E4
  compact : IsCompact K
  sep : law.sep d (tests l)
  clear : law.clear d (tests l) K

#print axioms SectorGap.Fit.clear_A
#print axioms SectorGap.Fit.clear_P
#print axioms SectorGap.Fit.front
#print axioms SectorGap.Fit.sep_compact
#print axioms SectorGap.Fit.shrink_clear
end SectorGap.Fit
