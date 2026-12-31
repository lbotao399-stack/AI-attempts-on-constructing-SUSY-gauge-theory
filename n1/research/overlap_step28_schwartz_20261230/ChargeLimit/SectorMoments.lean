import ChargeLimit.SectorUniform

/-! Exact index moments as derivatives, with no differentiation
under an unsigned or a signed gauge integral. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap
variable {L : Regulators} {g : 𝓢(Points k,ℂ)}

def moment (d : ℕ) (t : ℝ) (q : ℂ) := phase t q * (I*q)^d

def series (v : Range k → ℂ) (t : ℝ) := ∑ j, phase t j.val * v j

lemma moment_deriv (d : ℕ) (q : ℂ) (t : ℝ) :
    HasDerivAt (fun s => moment d s q) (moment (d+1) t q) t := by
  have he : HasDerivAt (fun s => phase s q) (phase t q * (I*q)) t := by
    simpa [phase] using! ((((hasDerivAt_id' t).ofReal_comp).const_mul I).mul_const q).cexp
  have hh : moment (d+1) t q = phase t q * (I*q) * (I*q)^d := by
    rw [moment,pow_succ',← mul_assoc]
  rw [hh]
  exact he.mul_const _

theorem series_deriv (v : Range k → ℂ) (d : ℕ) :
    iteratedDeriv d (series v) = fun t => ∑ j, moment d t j.val * v j := by
  induction d with
  | zero =>
    funext t
    simp [series,moment]
  | succ d ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro j _
    exact (moment_deriv d j.val t).mul_const _

theorem probe_deriv (hl : L.Scaling) (n d : ℕ) (t : ℝ) (l : Fin k → Paper.Field)
    (g : 𝓢(Points k,ℂ)) :
    iteratedDeriv d (fun s => probe L l g (phase s) n) t =
      probe L l g (moment d t) n := by
  have he : (fun s => probe L l g (phase s) n) =
      series (fun j : Range k => probe L l g (pick j.val) n) :=
    funext fun s => probe_sum hl l g (phase s) n
  rw [he,series_deriv,probe_sum hl l g (moment d t)]

end ChargeLimit.Sector
