import MagneticVacuum.Signal
import FixedWords.Selection

/-! First thin the axes for detection, then take the ordinary limit on those same axes. -/

noncomputable section

open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Xi
namespace MagneticVacuum
variable {P : Programme}

open MeasureTheory FixedWords LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.Split

theorem selection {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr}
    (hA : Basis P.R z D) {X : Auxiliary P} (u : Signal X) :
    ∃ s : Selection P.R, Detect X s.p s.c := by
  obtain ⟨p, c, hp, hc, sig⟩ := u
  have m : ∀ {Λ : Fam} (_ : Multi Λ) (p c : ℕ → ℕ), Multi fun i N => Λ (p i) (c N) := fun h p c =>
    ⟨fun _ _ => h.addL _ _, fun _ _ => h.smulL _ _, fun _ _ => h.addR _ _, fun _ _ => h.smulR _ _⟩
  obtain ⟨q, e, hq, he, conv⟩ := window_limits_open (W := {p : E4 × E4 | p.1 ≠ p.2})
    (m (multiA P.R) p c) isOpen_univ (isOpen_ne_fun continuous_fst continuous_snd) fun k V K hK _ hW =>
    (windows_A hA V hK fun i j l => Set.disjoint_left.2 fun x hx hy => hW i j l (Set.mk_mem_prod hx hy) rfl).sub hp hc
  let box : ℕ → Schwinger := fun i k V f => limUnder atTop fun N => P.R.corr (p (q i)) (c (e N)) V f
  let S : Schwinger := fun k V f => limUnder atTop fun i => box i k V f
  refine ⟨⟨p ∘ q, c ∘ e, hp.comp hq, hc.comp he, S, box, fun k V f hf => ?_⟩,
    detect_sub sig hq he⟩
  obtain ⟨v, u, hu, hv⟩ := conv k V f hf.1 (fun _ => Set.subset_univ _) fun i j l p hp same => by
    have a := hf.2 i j l p.1 hp.1 p.2 hp.2
    exact (ne_of_lt a) (congrArg (fun x : E4 => x 0) same)
  have eq : u =ᶠ[atTop] fun i => box i k V f :=
    hu.mono fun i hi => hi.limUnder_eq.symm
  exact ⟨(hu.and eq).mono fun i ⟨hi, ei⟩ => by rw [ei] at hi; exact hi, tendsto_nhds_limUnder ⟨v, hv.congr' eq⟩⟩

end MagneticVacuum

#print axioms MagneticVacuum.selection
