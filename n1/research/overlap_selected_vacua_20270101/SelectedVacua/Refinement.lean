import SelectedVacua.Character
import MagneticVacuum.Selection

/-! Keep both refinement maps in MagneticVacuum.Selection.selection. Compactness alone suffices for this part. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
open MagneticVacuum GoT.Theory LatticeGap.Xi LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}
open LatticeDag.Xi FixedWords

def Refinable (R : Renormalization tr) : Prop :=
  ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    ∃ (q e : ℕ → ℕ) (hq : StrictMono q) (he : StrictMono e) (S : Schwinger),
      LimitIs (R.sub (p ∘ q) (c ∘ e) (hp.comp hq) (hc.comp he)) S

theorem refinement {z : ℕ → ℕ → Label → Test → ℂ} (hA : Basis P.R z D) :
    Refinable P.R := by
  intro p c hp hc
  have m : ∀ {Λ : Fam} (_ : Multi Λ) (p c : ℕ → ℕ), Multi fun i N => Λ (p i) (c N) := fun h p c =>
    ⟨fun _ _ => h.addL _ _, fun _ _ => h.smulL _ _, fun _ _ => h.addR _ _, fun _ _ => h.smulR _ _⟩
  obtain ⟨q, e, hq, he, conv⟩ := window_limits_open (W := {p : E4 × E4 | p.1 ≠ p.2})
    (m (multiA P.R) p c) isOpen_univ (isOpen_ne_fun continuous_fst continuous_snd) fun k V K hK _ hW =>
    (windows_A hA V hK fun i j l => Set.disjoint_left.2 fun x hx hy => hW i j l (Set.mk_mem_prod hx hy) rfl).sub hp hc
  let box : ℕ → Schwinger := fun i k V f => limUnder atTop fun N => P.R.corr (p (q i)) (c (e N)) V f
  let S : Schwinger := fun k V f => limUnder atTop fun i => box i k V f
  refine ⟨q,e,hq,he,S,⟨box, fun k V f hf => ?_⟩⟩
  obtain ⟨v, u, hu, hv⟩ := conv k V f hf.1 (fun _ => Set.subset_univ _) fun i j l p hp same => by
    have a := hf.2 i j l p.1 hp.1 p.2 hp.2
    exact (ne_of_lt a) (congrArg (fun x : E4 => x 0) same)
  have eq : u =ᶠ[atTop] fun i => box i k V f :=
    hu.mono fun i hi => hi.limUnder_eq.symm
  exact ⟨(hu.and eq).mono fun i ⟨hi, ei⟩ => by rw [ei] at hi; exact hi, tendsto_nhds_limUnder ⟨v, hv.congr' eq⟩⟩

end SelectedVacua

#print axioms SelectedVacua.refinement
