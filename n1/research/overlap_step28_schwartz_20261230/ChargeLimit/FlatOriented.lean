import ChargeLimit.FlatNorm
import ChargeLimit.FlatFace
import ChargeLimit.FlatPolarization
import ChargeLimit.FlatWard

/-! The two separate reflected tests, with the spatial smears
and time orderings of the current and the thin word. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}
variable {c d x y z : ℝ} {F : ℝ → ℝ → ℝ}
variable {T : ℝ → ℝ → ℝ} {V W : Fin 3 → Current} {a b : Fin 3 → ℝ}

/-- The constant c allows for the finite spin-row comparison and the
normalization of the spatial profile. -/
def Oriented (c : ℝ) (ψ : Profile) (g₄ G : Current) (F T : ℝ → ℝ → ℝ) :=
  ∀ᶠ R in atTop,
    MatrixTest c (reflectedPair (normalized fixed) g₄ R)
      (pair (spread ψ R) G) (F R) ∧
    MatrixTest c (reflectedPair (normalized fixed) g₄ R)
      (pair (spread ψ R) (reverseOrder G)) (T R)

/-- Slab identity before removing the spatial sides. -/
def Slab (d : ℝ) (ψ : Profile) (F T : ℝ → ℝ → ℝ) (V : Fin 3 → Current) :=
  ∀ᶠ R in atTop, ∀ t, 0 < t → d = F R t - T R t + boundary (face ψ) V R t

theorem Oriented.polarized (q : Oriented c ψ g₄ G F T) (u : Slab d ψ F T V)
    (v : Average ψ) (e : Inversion g₄) (w : TwoSided G K m ρ L M) :
    Polarized (2*c) d (panel (corr (normalized fixed)) g₄) (panel (corr ψ) (bothOrders G))
      (fun R => F R - T R) (boundary (face ψ) V) := by
  filter_upwards [q,u,eventually_gt_atTop (0:ℝ)] with R hq hu hR
  obtain ⟨Z,hZ⟩ := fixed_shape.window
  obtain ⟨hc,hk⟩ := hZ.scaled hR
  obtain ⟨hc',hk'⟩ := window_data v.corr.1 v.corr.2 hR
  refine ⟨hq.1.combine hq.2 (pow_pos hR 3) ?_ ?_
    (read_cont e.cont hc hk) (read_cont w.kernel.cont hc' hk'),hu⟩
  · intro t ht
    rw [e.pair_eq fixed_shape hR ht,e.panel_odd fixed_shape hR ht]
  · exact fun _ ht => (w.sum_pair v hR ht).symm

end ChargeLimit.Flat
