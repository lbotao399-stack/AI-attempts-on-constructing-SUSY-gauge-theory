import SectorGap.FitRows

/-!
# One coefficient vector per scale

The start indices may depend on the entire compact set and the word.
Once these are fixed, a finite certificate may mix arbitrary active
spectators. The estimate on the limit has a single vector c j for
all spectators in both geometries.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap.Xi Handoff

variable {L : Type} {d : ℝ} {k : ℕ} {f : stage → Words L} {F : Words L}
  {r rate : ℕ → ℝ} {p : Profiles} {v w : L} {x : Fin k → L}

theorem Rows.choose (h : Rows d f r rate p v w x) (lim : Limits d f F)
    (hd : 0 < d) (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ j, 0 < r j) :
    ∃ c, Estimate d F r rate p v w x c := by
  obtain ⟨R,C,start,hR,H⟩ := h
  choose c _ hc using fun j => (fixed_scale lim p r rate v w x C start j (hR j)).mp (H j)
  refine ⟨c,fun s => ⟨C s,?_⟩⟩
  filter_upwards [eventually_ge_atTop (start s),ready hd hr hp s p]
    with j hj safe z hz h₁ h₂ e e₁ e₂ e₃
  exact hc j ⟨s,hj,z,hz,h₁,h₂,e,e₁,e₂,e₃,safe z hz h₁ h₂ e e₁ e₂ e₃⟩

theorem Estimate.tests {c : ℕ → Coeff k} (h : Estimate d F r rate p v w x c)
    (lim : Limits d f F) : Rows d f r rate p v w x := by
  choose C hC using h
  choose start hs using fun s => eventually_atTop.mp (hC s)
  refine ⟨fun j => ‖c j‖,C,start,fun j => norm_nonneg _,fun j => ?_⟩
  refine (fixed_scale lim p r rate v w x C start j (norm_nonneg (c j))).mpr
    ⟨c j,by simp,fun u => ?_⟩
  exact hs u.s j u.live u.z u.mem u.h₁ u.h₂ u.e u.first u.second u.last

theorem rows_iff (lim : Limits d f F)
    (hd : 0 < d) (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ j, 0 < r j) :
    Rows d f r rate p v w x ↔ ∃ c, Estimate d F r rate p v w x c :=
  ⟨fun h => h.choose lim hd hr hp,fun ⟨_,h⟩ => h.tests lim⟩

#print axioms SectorGap.Fit.Rows.choose
#print axioms SectorGap.Fit.Estimate.tests
#print axioms SectorGap.Fit.rows_iff
end SectorGap.Fit
