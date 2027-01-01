import SectorGap.WordTests

/-!
# Scalar limits on the small torus

Each converging rectangle defines one linear form per slot. The limit
is taken before descent. Refining the selection preserves convergence
of the time ordered words with exactly the same Schwinger functions.
-/

noncomputable section
namespace SectorGap.Handoff
open Filter Topology GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi

theorem to_limit {F : stage → ℂ} {c : ℂ} :
    (Tiny fun i N => F (i,N) - c) ↔ Tendsto F tails (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  simp only [Tiny, tails_iff, dist_eq_norm]

theorem to_zero {F : stage → ℂ} :
    (Tiny fun i N => F (i,N)) ↔ Tendsto F tails (𝓝 0) := by
  rw [← to_limit]
  simp only [sub_zero]

theorem in_tails {F : stage → ℂ} {c : ℂ}
    (h : IterLim (fun i N => F (i,N)) c) : Tendsto F tails (𝓝 c) :=
  to_limit.mp (tiny_of_iterLim h)

variable {P : Programme} {X : Auxiliary P} {s : Selection P.R}
variable {q e : ℕ → ℕ}

def restrictSelection (s : Selection P.R) (hq : StrictMono q) (he : StrictMono e) :
    Selection P.R where
  p := s.p ∘ q
  c := s.c ∘ e
  hp := s.hp.comp hq
  hc := s.hc.comp he
  S := s.S
  limit := by
    obtain ⟨box,h⟩ := s.limit
    refine ⟨box ∘ q,fun k V f hf => ?_⟩
    obtain ⟨hi,ho⟩ := h k V f hf
    exact ⟨(hq.tendsto_atTop.eventually hi).mono fun i h' =>
      h'.comp he.tendsto_atTop, ho.comp hq.tendsto_atTop⟩

theorem refine_words (leaves : PeriodicLimits X) (energy : P.VacuumEnergyZero)
    (s : Selection P.R) (hq : StrictMono q) (he : StrictMono e) :
    ∃ u v : ℕ → ℕ, StrictMono u ∧ StrictMono v ∧ Converges X s (q ∘ u) (e ∘ v) := by
  obtain ⟨u,v,hu,hv,h⟩ := leaves (restrictSelection s hq he) (energy _)
  exact ⟨u,v,hu,hv,h.wordsA,h.words⟩

/-- No condition on a null label is used in taking this limit. -/
theorem slot_limits (cv : Converges X s q e) :
    ∃ p : Slot X.d → Label →ₗ[ℂ] ℂ, ∀ a V,
      Tendsto (fun z => small X s (along q e z) a V) tails (𝓝 (p a V)) := by
  have has (a : Slot X.d) (V : Label) :
      ∃ b, IterLim (fun i N => small X s (q i,e N) a V) b :=
    cv.words (a.left ++ (V,a.f) :: a.right) (sepP_shrink subset_rfl a.valid)
  choose f hf using has
  have linear (a : Slot X.d) (V W : Label) (c : ℂ) :
      f a (c • V + W) = c * f a V + f a W := by
    apply (hf a _).unique
    apply (((hf a V).mul_left c).add (hf a W)).congr_ev
    exact Eventually.of_forall fun i => Eventually.of_forall fun N =>
      (Periodic.corr_label X _ _ a.left a.right V W c a.f).symm
  have zero (a : Slot X.d) : f a 0 = 0 := by
    have h' := linear a 0 0 1
    rw [one_smul,zero_add,one_mul] at h'
    exact (add_eq_left.mp h'.symm)
  let p (a : Slot X.d) : Label →ₗ[ℂ] ℂ :=
    { toFun := f a
      map_add' := fun v w => by simpa only [one_smul,one_mul] using linear a v w 1
      map_smul' := fun c v => by
        simpa only [add_zero,zero,RingHom.id_apply, smul_eq_mul] using linear a v 0 c }
  exact ⟨p,fun a V => in_tails (hf a V)⟩

#print axioms SectorGap.Handoff.to_limit
#print axioms SectorGap.Handoff.to_zero
#print axioms SectorGap.Handoff.in_tails
#print axioms SectorGap.Handoff.restrictSelection
#print axioms SectorGap.Handoff.refine_words
#print axioms SectorGap.Handoff.slot_limits
end SectorGap.Handoff
