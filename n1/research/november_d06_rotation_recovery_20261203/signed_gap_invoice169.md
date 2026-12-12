# R169: a single original hard gap plus a tiny clipped tail cannot carry propagating odd sources

D06 Issue #300 / PR #303, original Wilson–Majorana, Renko6626,
native ChatGPT GPT-6 Astra root. Parent a8c4e8e99abf24a1b98b48fd45ecac426eaf90b0,
frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Use the exact
original thermal odd-source proof at 5884e998493c44981587568f31c21cfe000da252,
n1/research/october_ym_majorana_20261124/wilson/signed_window/
critical_mass_subpole_separated_sources.md and the adjacent
critical_mass_subpole_physical_endpoint.md with its review.
The main audit of this framework is
wilson_critical_endpoint_supplier_audit_dec12.md on
b269cb361075db617fe1ebf15dbb9d66de2fc45b. Here we isolate the
dependence on the singular cutoff, not a different regulator or
proof of failure of physical supersymmetry.

## 1. A moving-gap upper bound with the original source coefficients

At each actual original signed thermal cutoff, suppose \(Z_m>0\)
and on a gauge event \(G\) the original Pfaffian \(P_m\) is positive
and every singular pair of \(D_m\) has size at least \(u=u_N\).
Set \(n=6V\), and let
\[
   M_u(U)=\prod_{j=1}^n \max(s_j(D_m(U)),u).
\]
Assume \(0<u\le1\) with \(u^{-1}\) at most a fixed power of \(N\);
assume also the normalized exceptional *clipped* bound
\(\int_{G^c} e^{-\beta E_W} M_u\,dU/Z_m\le \varepsilon_N\),
where \(\varepsilon_N\) beats every fixed inverse power of \(N\).
These are the ingredients of the direct gap-matched hard clipping
transfer applied to the **same** original thermal law. There is no
such assumption about the purely positive all-AP representative.

For any fixed \(2k\) original Grassmann row factors of norms ≤1,
the unnormalized coefficient at a field is bounded in absolute value
by
\[
  \binom nk u^{-k} M_u(U).
\]
For clarity, use unitary skew block form of the actual charge
matrix times \(D_m\), leaving row Euclidean norms invariant.
The paired singular values of the skew matrix are those of \(D_m\)
because the charge matrix is unitary. Expand the finite Berezin
coefficient: choose the \(k\) unfilled skew pairs, leaving the
product of their complementary pair entries, multiplied by the
determinant of the \(2k\) rows on the chosen \(2k\) columns. The
last determinant is at most one by Hadamard. Each product of
remaining pair singulars is bounded by \(u^{-k}M_u\).
This proof keeps full row factors, including zero-mode coefficients;
it does not use an inverse at a singular field. The combinatorial
factor is only polynomial for the stated fixed k. It is not needed
if the original stronger complementary comass bound is provided
directly. In particular it is enough to assume the single clipped
product exceptional bound, not to independently assume every
fixed-degree rare cofactor bound. The same bound controls bad
vacuum absolute mass; since the original \(G\)-part has positive
sign, \(\int_G e^{-\beta E_W}P_m/Z_m\le1+\varepsilon_N\).

For two clusters each with an odd number of rows, let their
periodic separation be \(d_N\). On \(G\) conjugate the literal
finite-stencil inverse by \(e^{s f}\), where \(f\) is truncated
periodic distance to one support and \(s=\log(1+u/16)\). The original
eight unitary hops give norm change at most \(8(e^s-1)\le u/2\)
of the direct Wilson operator (mass and diagonal terms unaffected).
The inverse perturbation estimate is at most \(2/u\), and hence the
cross-cluster contraction is at most \(2u^{-1}e^{-c u d_N}\).
This works with real seam signs and keeps the original charge form;
the Grassmann covariance charge factor is local unitary. Every
odd–odd Wick matching must cross at least once and all other pairs
are bounded by \(1/u\). Leave every within-cluster contact and every
bounded gauge spectator in the original word. Therefore normalizing
by the true \(Z_m\) gives a bound of the form
\[
  N^{C_k}u^{-k}e^{-c u d_N}
       +N^{C'_k}u^{-k}\varepsilon_N
\]
after any prescribed polynomial coefficient, row, spectator and
term-count budgets at fixed degree. No alteration of the original
thermal sources or of a conditional sign law occurs.

## 2. The scales do not overlap for this method

If a specified separated odd word has an inverse-polynomial lower
bound on the claimed sequence, the last display forces
\(u_N d_N=O(\log N)\) along that sequence. At fixed physical positive
separation \(d_N\gtrsim1/a\), this requires
\(u_N=O(a\log N)\). Alternatively, if \(u_N/(a\log N)\to\infty\),
all such compact physically separated odd reflected norms vanish.
Under the original physical generation, grading and supercharge
algebra/domain assumptions of the pinned endpoint theorem, this
annihilates the odd Hilbert space and hence all translations on the
common domain. This reasoning is conditional on a claimed nontrivial
original limit, not an unconditional classification of Wilson
lattice sources or a proof about the all-AP cutoff representative.

The analytic regime of sliding_cutoff169.md, including
\(u=\beta^{-(1+\gamma)}\) for \(0<\gamma<1/2\), satisfies
\(u/(a\log N)\to\infty\) at \(\beta=4\log N,\ a\asymp N^{-1/2}\).
It cannot be reached for a propagating graded physical sequence by
just proving that whole original good-event gap plus negligible
clipped-product tail on the same law. Keeping finite-read hard
clipping useful for a robust even comparison is not itself
forbidden. What cannot also be imposed is this joint hard-gap
and absolute negligible-tail package on the entire matrix for
the target graded sequence. A different supplier must retain the
physical soft odd modes (e.g. a separately controlled soft sector)
or use estimates that do not imply this absolute exceptional
cofactor tail. No such supplier or full D06 estimate is claimed.

