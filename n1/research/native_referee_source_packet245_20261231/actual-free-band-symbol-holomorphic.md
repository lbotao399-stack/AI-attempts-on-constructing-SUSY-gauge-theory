# Actual old measured/smooth free band analytic symbol source (no native replay)

Companion actual Curvature §§11–13 terminal LocalExpansion source. Pin original overlap_occupied_bands_dec24.md §§1–3 (1)–(5); original Curvature §2, native OriginalShortBoxFourier851 (literal real finite reversal), OriginalShortAliasGraph851 (linear coarse alias map), OriginalShortWilsonSlope851 (literal real principal directional derivative), and actual all-AP source note. The following is an exact analytic source implementation recipe, not a new arbitrary free symbol.

Use original lattice gamma Γ,γ and actual measured j=1, θ_M=2/(M+1) or separate comparative j=4, θ_M=1/M. Original geometric box h_M(q) is finite centered Fourier average ∏ [Σ_{a=−(M−1)/2}^{(M−1)/2}e^{i a q_μ}/M], so removable sine quotient never needs separate branch. Exact free alias q_r=(p+2πr)/M with centered representative and retained offset translation phase. Define k=−1+Σ(1−cos q), Ω²=k²+Σ sin² q. Let b_μ=2 sin(q_μ/2); k=−1+Σ b²/2 and sin² q=b²−b⁴/4. Expand: Ω²=1+½Σ_{μ<ν}b_μ²b_ν² exactly, hence real Ω≥1. Uniform bounds on fixed complex strip follow finite trig polynomials; shrink until Re Ω²>1/2 by uniform derivative bounds over real compact torus. Principal analytic sqrt then gives Ω>0 on real q. Original Ω+k lower on real q: Ω≥1 implies Ω+k≥Σ b²/2, and near 0 it vanishes quadratically with gradient zero. Uniform second derivatives on strip give imaginary variation ≤C|y|(|Re q|+|y|) on centered cube; hence Ω+k≥c|Re q|² in sufficiently small cone |y|≤c'|Re q| (modulus, not real part). For nonprincipal aliases r≠0, |Re q_r|≥π/M, and bounded |Im p| gives cone. Finite geometric average bound for alias component r_μ nonzero: |h_M(q_{r,μ})|≤C/(1+|r_μ|), including phase with true offsets, and zero components bounded by e^{|Im p|/2}. Since θ_M∼1/M and |sin q|/(|Ω+k|)≤C/|Re q|, nonprincipal u=θ Σ_{r≠0} h^{2j} sin q_r/(Ω+k) bounded uniformly in complex p by C Σ_{r∈ℤ⁴}∏_μ(1+|r_μ|)^−2. Uniform analyticity on fixed strip via finite sums and uniform derivative bounds on smaller strip (Cauchy), independent M, j∈{1,4}. This is actual alias sum, no omission of the principal singular mode.

Principal q=p/M: d=M sin q, D=M²(Ω(q)+k(q)), A=Mθ_M h_M(q)^{2j}. Exact d·d=D(Ω−k) by definition of Ω². Set H=D(1+u·u)+2A d·u+A²(Ω−k). With v=u+Ad/D wherever D≠0, exact D(1+v·v)=H. Therefore actual band P=½(1−Γ)+Γ D/H+iΓ slash(Du+Ad)/H; this is globally regular through principal pole. At p=0, D,d=0, Ω−k=2, A=Mθ≥1, H(0)=2A²≥2. All numerators and H uniformly bounded with uniformly bounded first derivatives on smaller complex strip: D=M² times quadratic zero of Ω+k, |p| bounded inside real cube; d=M times linear zero sin; A bounded. On real p away from fixed origin ball, D≥c|p|² and H=D(1+v²)≥D; in small ball H≥1 by uniform derivative bound. Thus H stays bounded away from 0 on common thinner complex strip. This proves actual operator-norm analytic and uniform P bound with explicit quotient. Across cube charts, actual alias relabel shifts q_r and h factors periodically with matching offset phase, so actual P extends periodic; no chart-dependent arbitrary v. The exact derivative ∂_μ P(0)=iΓγ_μ/(2Mθ) follows D vanishing to order2, d derivative identity and A,H at zero (same prior native principal directional pieces). Original graph representation at real p≠0 confirms P orthogonal and T0=2P−1 involutive; identity extends holomorphically by identity theorem (iterate one variable). At p=0 P=P_−, no singularity or fake omission. The operator-valued Fourier source previously given now applies to this actual P; coefficient bound uniform in M at a fixed strip width. Rectangular symbol is actual box/smooth map with literal j/L path and fixed phase, its finite alias weights ν all included; uniform strip via actual finite reversal and shifted geometric box, not use arbitrary interpolation.

Native minimal gap: current OriginalShortWilsonSlope851 gives only real principal derivative, not this complex holomorphic strip/denominator. Native OriginalShortBandGraph851 abstract projection assumes exact graph rows, not the concrete analytic quotient. A precise native next producer is define finite alias u and the analytic P formula via Complex.sqrt restricted to Re Ω²>0 (positive branch), prove trig polynomial identity, conical denominator and finite geometric bound, uniform H lower then ContDiff/analytic, and register coefficient integrals/phase. This is actual original physical free layer required by Curvature P/H, not an alternate conditional reference. Source math no replay/score.

## Tiny native actual Wilson symbol polynomial precursor (4.32 source only)

This is a genuine first analytic identity for the actual free kernel, small Mathlib-only module candidate. Express b²/2=1−cos q, so no half-angle API needed, and use exact complex trig identity at arbitrary complex q:
~~~lean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.Tuple.Basic
noncomputable section
open scoped BigOperators
namespace ActualOldBand
open Complex
def d (q : Fin 4 → ℂ) (i : Fin 4) : ℂ := 1 - Complex.cos (q i)
def k (q : Fin 4 → ℂ) : ℂ := -1 + ∑ i,d q i
def omegaSq (q : Fin 4 → ℂ) : ℂ := (k q)^2 + ∑ i,(Complex.sin (q i))^2
theorem omegaSq_pair (q : Fin 4 → ℂ) :
    omegaSq q = 1 + 2*(d q 0*d q 1 + d q 0*d q 2 + d q 0*d q 3 +
      d q 1*d q 2 + d q 1*d q 3 + d q 2*d q 3) := by
  simp only [omegaSq,k,d,Fin.sum_univ_four]
  linear_combination Complex.sin_sq_add_cos_sq (q 0) +
    Complex.sin_sq_add_cos_sq (q 1) + Complex.sin_sq_add_cos_sq (q 2) +
    Complex.sin_sq_add_cos_sq (q 3)
end ActualOldBand
#print axioms ActualOldBand.omegaSq_pair
~~~
Exact actual k, Ω², and pair form from original Bands(2). The free branch analytic lower requires additional real/complex continuity; not claimed by this theorem. API import/path/name and tactic are unreplayed. The mathematical identity follows by expanding k² and subtracting exactly four sin²+cos²−1 terms; if linear_combination fails use ring_nf and linear combination with the same four equalities. This is a source candidate only; do not count as PASS before exact replay.