import ChargeLimit.ContactFreedom
import ChargeLimit.AxialPeriod

/-! Keep the same bare trajectory, including cutoff, volume, coupling
and denominator at every step. Only the field normalization varies. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology
variable {L : Regulators} {i k : Fin 4} {b : ℕ → ℂ}

def tune (L : Regulators) (z : ℕ → ℂ) : Regulators :=
  { L with Z := fun r => z r • (1:MatrixZ) }

lemma scalar_row (z : ℂ) (l : Paper.Field) : EigenRow (z • (1:MatrixZ)) l := by
  intro m hm
  apply identity_row l m
  exact fun h => hm (by rw [Matrix.smul_apply,h,smul_zero])

structure Channel (L : Regulators) (i k : Fin 4) (b : ℕ → ℂ) : Prop where
  scales : L.Scaling
  index : Finite.Protected L
  active : ∀ n, L.denominator n ≠ 0
  completed : ∀ n (f : Points 2 → ℂ),
    hierarchy (L.N n) (L.a n) (L.β n) L.c (L.Z n) (doublet i k) f = 0
  ordered_zero : ∀ (f : 𝓢(Points 2,ℂ)), TimeOrdered f → ∀ n, L.correlation (doublet i k) f n = 0
  samples : ∀ (f : 𝓢(Points 2,ℂ)) n, L.correlation (doublet i k) f n =
    b n * Cubes.quadrature (L.N n) (L.a n) (Cubes.diagonal f)

theorem retune (hs : L.Scaling) (hp : Finite.Protected L) (hne : i ≠ k) (b : ℕ → ℂ) :
    ∃ z, Channel (tune L z) i k b := by
  choose z hz using fun r => prescribe (L.N r) (hs.positive r) (L.β r) hs.cutoff hne (b r)
  have hc (n : ℕ) (f : Points 2 → ℂ) :
      hierarchy (L.N n) (L.a n) (L.β n) L.c (z n • (1:MatrixZ)) (doublet i k) f = 0 :=
    selection (hp n) _ _ (fun _ => scalar_row _ _) (doublet_charge i k) _
  refine ⟨z,⟨hs.cutoff,hs.positive,hs.spacing,hs.period,hs.coupling,fun _ => scalar_grade _⟩,
    hp,always_normalized (L:=L) hs,hc,?_,?_⟩
  · intro f hf n
    exact (ordered (L.N n) (L.a n) (L.β n) (c:=L.c) (z n • (1:MatrixZ)) (doublet i k) hf).symm.trans
      (hc n f)
  intro f n
  exact (scaled hs.cutoff (hp n) (L.a n) (L.β n) (z n) i k f).trans (by rw [hz n]; rfl)

theorem trajectories {a β t : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (h₀ : Tendsto a atTop (𝓝 0))
    (hb : Tendsto β atTop atTop) (ht : ∀ n, 0 ≤ t n) (htop : Tendsto t atTop atTop) :
    ∃ L : Regulators, L.a = a ∧ L.β = β ∧ L.Scaling ∧ Finite.Protected L ∧
      (∀ n, t n < (L.N n : ℝ) * L.a n) ∧
      Tendsto (fun n => (L.N n : ℝ) * L.a n - t n) atTop (𝓝 0) ∧
      ∀ i k : Fin 4, i ≠ k → ∀ b : ℕ → ℂ, ∃ z, Channel (tune L z) i k b := by
  obtain ⟨L,ha,hb,_,hs,hp,_,hh,he⟩ :=
    protected_sequence ha h₀ hb (Z:=fun _ => 1) (fun _ => id_graded) ht htop
  exact ⟨L,ha,hb,hs,hp,hh,he,fun _ _ h => retune hs hp h⟩

end ChargeLimit.Contact
