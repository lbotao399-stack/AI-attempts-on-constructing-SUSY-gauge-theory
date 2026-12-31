import PeriodicTests.Readings
import FixedWords.Periodic

/-! The joint extraction in FixedWords.Periodic with both orders supplied by Baire for P. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open FixedWords LatticeDag.Xi LatticeDag.Compact LatticeDag.BoundsSplit

variable {P : Programme}

theorem converges_tests {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (hA : Basis P.R z D) {X : Auxiliary P} (hP : Pointwise X)
    (s : Selection P.R) : ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ Converges X s q e := by
  have m : ∀ {Λ : Fam} (_ : Multi Λ) (p c : ℕ → ℕ), Multi fun i N => Λ (p i) (c N) := fun h p c =>
    ⟨fun _ _ => h.addL _ _, fun _ _ => h.smulL _ _, fun _ _ => h.addR _ _, fun _ _ => h.smulR _ _⟩
  obtain ⟨q, e, hq, he, h⟩ := window_limits_open (m (multiA P.R) s.p s.c) isOpen_univ Split.isOpen_ne fun k V K hK _ hW =>
    (windows_A hA V hK fun i j l => Set.disjoint_left.2 fun x hx hy => hW i j l (Set.mk_mem_prod hx hy) rfl).sub s.hp s.hc
  obtain ⟨q', e', hq', he', h'⟩ := window_limits_open (m (multiP X) (s.p ∘ q) (s.c ∘ e)) (isOpen_cube X.d) (isOpen_apart X.d_pos) fun k V K hK hO hW =>
    (separated_windows hP V hK hO hW).sub (s.hp.comp hq) (s.hc.comp he)
  refine ⟨q ∘ q', e ∘ e', hq.comp hq', he.comp he', fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨hc, hd⟩ := hl
    set f : Fin l.length → Test := fun j => (l.get j).2
    have ht : tests l = List.ofFn f := by
      conv_lhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
      rfl
    rw [ht] at hc hd
    obtain ⟨c, h⟩ := h _ (fun j => (l.get j).1) f (fun j => hc _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)) (fun _ => Set.subset_univ _) fun i j lt p hp e =>
      Set.disjoint_left.1 (List.pairwise_ofFn.1 hd lt) hp.1 (e ▸ hp.2)
    refine ⟨c, ?_⟩
    have := h.sub hq' he'
    simp only [famA, ← corrA_ofFn] at this
    rwa [show (List.ofFn fun j => ((l.get j).1, f j)) = l from List.ofFn_get l] at this
  · set f : Fin l.length → Test := fun j => (l.get j).2
    have ht : tests l = List.ofFn f := by
      conv_lhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
      rfl
    rw [ht, sepP_ofFn] at hl
    obtain ⟨c, h⟩ := h' _ (fun j => (l.get j).1) f hl.1 hl.2.1 hl.2.2
    refine ⟨c, ?_⟩
    simp only [famP] at h
    rwa [show (List.ofFn fun j => ((l.get j).1, f j)) = l from List.ofFn_get l] at h

theorem limits_tests {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (hA : Basis P.R z D) {X : Auxiliary P} (hP : Pointwise X) :
    PeriodicLimits X := fun s _ => converges_tests hA hP s

end PeriodicTests

#print axioms PeriodicTests.converges_tests
#print axioms PeriodicTests.limits_tests
