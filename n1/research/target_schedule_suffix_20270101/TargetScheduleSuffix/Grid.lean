import TargetScheduleSuffix.Compensate

/-! The geometric data are kept separate from the fitted couplings, compensation and vacuum functions. No provisional Schedules object is required. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open TargetReconstruction.Energy
attribute [local instance] History.ng History.space History.conj
open TargetReconstruction Paper Paper.Step14DependentScalarRead

structure Grid where
  c : SU2 → ℝ
  p : ℕ → ℝ
  n : ℕ → ℕ → ℕ → ℕ+
  R : ℝ
  lo : ℝ
  hi : ℝ
  C₁ : ℝ
  k : ℕ
  K : ℕ
  cutoff : IsCutoff c
  period : ∀ i, 0 < p i
  periods : Tendsto p atTop atTop
  cells : ∃ ℓ > 0, ∀ᶠ i in atTop, ∃ H : ℕ, p i = 2 * H * ℓ
  first : ∀ i, p 0 ≤ p i
  third : ∀ i, 3 * p i ≤ p (i+k)
  sites : ∀ i, Tendsto (fun N => (n 0 i N : ℝ)) atTop atTop
  same : ∀ l i N, n l (i+k) N = n (l+1) i (N+K)
  positive : 0 < R
  left : 0 ≤ lo
  right : hi ≤ R / 8
  width : 0 < C₁
  space : lo + 4 * C₁ ≤ hi

structure Fits (G : Grid) where
  run : ∀ (_ _ n : ℕ), History n
  κ : ℝ
  small : ∀ l i N, G.R ≤ (run l i N).r 0 / 8
  real : ∀ l i N, RealSteps (run l i N)

structure Functions (c : SU2 → ℝ) where
  A : ℕ+ → ℂ → ℂ
  P : ℕ+ → ℂ → ℂ
  A_eq : ∀ n, ∀ b : ℝ, A n b = partitionA n c b
  P_eq : ∀ n, ∀ b : ℝ, P n b = partitionP n c b

variable (G : Grid) (T : Fits G) (V : Functions G.c)

theorem trial_bound (l i N : ℕ) : G.hi ≤ (T.run l i N).r 0 / 8 := by
  linarith [G.positive,G.right,T.small l i N]

theorem in_disk (l i N : ℕ) {t : ℝ} (e : t ∈ Icc G.lo G.hi) :
    domain (T.run l i N) t := real_domain _ G.left (trial_bound G T l i N) e

def family : Schedules where
  c := G.c
  p := G.p
  n := G.n
  R := G.R
  lo := G.lo
  hi := G.hi
  C₁ := G.C₁
  k := G.k
  K := G.K
  b := fun l i N => bareCurve (T.run l i N) T.κ
  u := fun l i N δ => (scalarCurve (T.run l i N) δ).re
  F := fun l i N => compensated (T.run l i N) T.κ (V.A (G.n l i N))
  FP := fun l i N => compensated (T.run l i N) T.κ (V.P (G.n l i N))
  cutoff := G.cutoff
  period := G.period
  periods := G.periods
  cells := G.cells
  first := G.first
  third := G.third
  sites := G.sites
  same := G.same
  bare := fun l i N _ e => bare_real _ _ (in_disk G T l i N e)
  F_eq := fun l i N _ e => compensated_real _ _ _ _ (V.A_eq _) (T.real l i N) (in_disk G T l i N e)
  FP_eq := fun l i N _ e => compensated_real _ _ _ _ (V.P_eq _) (T.real l i N) (in_disk G T l i N e)

def registered : Registered (family G T V) where
  run := T.run
  κ := T.κ
  base := trial_bound G T
  io := fun _ _ _ t _ => bare_re _ _ t

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.Grid
#print axioms TargetScheduleSuffix.Fits
#print axioms TargetScheduleSuffix.Functions
#print axioms TargetScheduleSuffix.trial_bound
#print axioms TargetScheduleSuffix.in_disk
#print axioms TargetScheduleSuffix.family
#print axioms TargetScheduleSuffix.registered
