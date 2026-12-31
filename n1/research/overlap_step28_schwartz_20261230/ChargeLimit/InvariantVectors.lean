import ChargeLimit.Admissible
import ChargeLimit.DistantBound
import ChargeLimit.TwoOrbits

/-! In finite vacuum rank every invariant vector has simultaneous
graph approximants for every pair of compact polynomials. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} (W : SectorBase T)

abbrev Fixed := (translations W).fixedSpace

def project : T.H →L[ℂ] Fixed W := (translations W).P

def omega : Fixed W := ⟨T.vacuum,fun a => W.vacuum_invariant a 1⟩

theorem projected_accessible {F : Op T} (hf : LocalPoly F) :
    (project W (F (vacuum (kinBase W))):T.H) ∈ Accessible T := by
  intro A B ha hb
  obtain ⟨C,hC⟩ := distant_bound (kinBase W) ha hf
  obtain ⟨D,hD⟩ := distant_bound (kinBase W) hb hf
  apply approx_closure (C:=C) (D:=D)
  apply (translations W).P_closure (a:=far) (controlled_convex ..)
  intro b
  filter_upwards [hC b,hD b] with t ht hu
  exact ⟨_,rfl,ht,hu⟩

def projectedWord (w : Word) : Fixed W := project W (vec (kinBase W) w)

lemma fixed_span {M : Submodule ℂ (Fixed W)} (hc : IsClosed (M : Set (Fixed W)))
    (h : ∀ w : Word, CompactWord w → projectedWord W w ∈ M) : M = ⊤ := by
  have hp : ∀ v : T.H, project W v ∈ M := by
    intro v
    refine closure_minimal ?_ (hc.preimage (project W).continuous) (W.cyclic v)
    intro u hu
    change project W u ∈ M
    induction hu using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨w,rfl⟩ := hw
      rw [← product_word]
      exact hc.mem_of_tendsto (((project W).continuous.tendsto _).comp (vec_cuts W w))
        (Eventually.of_forall fun n => h _ (truncated_compact n w))
    | zero => rw [map_zero]; exact M.zero_mem
    | add _ _ _ _ ih ik => rw [map_add]; exact M.add_mem ih ik
    | smul z _ _ ih => rw [map_smul]; exact M.smul_mem _ ih
  apply Submodule.eq_top_iff'.mpr
  intro x
  exact ((translations W).P_fixed x) ▸ (show (translations W).P x ∈ M from hp x)

variable [FiniteDimensional ℂ (Fixed W)]

theorem accessible (x : Fixed W) : (x:T.H) ∈ Accessible T := by
  let M := (Accessible T).comap (Fixed W).subtype
  have he : M = ⊤ := fixed_span W M.closed_of_finiteDimensional
    (fun _ hw => projected_accessible W (local_product T hw).1)
  exact (show x ∈ M by rw [he]; trivial)

end ChargeLimit.Vacua
