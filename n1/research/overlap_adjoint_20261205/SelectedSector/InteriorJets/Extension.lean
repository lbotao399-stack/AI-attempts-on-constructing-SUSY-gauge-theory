import InteriorJets.Recover

/-! The local data required of the unsplit physical reading and its held coordinate map. A single neighborhood serves all original chart points for this word. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded Filter Topology
variable {ι E Out : Type} [Fintype ι] [Fintype Out]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {chart : Set (ι → ℝ)}

structure Extension (N : ℕ) (u : E) (R D C P : ℝ) (target : Out → chart → ℂ) where
  argument : chart → E → ι → ℝ
  value : Out → chart → E → ℂ
  center : ∀ z, argument z u = z.val
  original : ∀ y z, value y z u = target y z
  smooth : ∀ z, ContDiff ℝ N (argument z)
  measured : ∀ a, Measurable (fun z => argument z a)
  smoothValue : ∀ y z, ContDiff ℝ N (value y z)
  measuredValue : ∀ y a, Measurable (fun z => value y z a)
  bounds : ∀ᶠ a in 𝓝 u,
    (∀ z k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (argument z) a‖ ≤ R * D^k) ∧
    (∀ z k, k ≤ N → ∑ y, ‖iteratedFDeriv ℝ k (value y z) a‖ ≤ C^k * P)

variable {N : ℕ} {u : E} {R D C P : ℝ} {target : Out → chart → ℂ}
    (ext : Extension N u R D C P target)
    {J χ T Seed : Type} [Fintype χ] (coord : J × χ ↪ ι)
    (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)

theorem central_read (d : ℝ) (b : picks g) (y : Out) (z : chart) (v : Fin 0 → E) :
    entry coord blocked g ext.argument u ext.value v R d b y z =
      part blocked g (fun j (w : chart) => radial coord (2*R) (8*R) j w.val)
        (fun j (w : chart) => radial coord R (d*R) j w.val) z (target y z) b := by
  rw [entry,iteratedFDeriv_zero_apply]
  simp only [split,part,weight,branch,profile,telescopeAt,share,ext.center,ext.original]

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.Extension
#print axioms XuGap.InteriorJets.central_read
