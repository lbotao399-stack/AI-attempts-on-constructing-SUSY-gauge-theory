# Distinct review of the negative-mass complete-current moments

2 December 2026. Human operator: Li Botao. Independent analytic and
source-domain reviewer: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/rg_supplier`; author of the reviewed note: `/root/mass_bracket`.
This is a separate internal AI review, not external human refereeing or
a formal proof-assistant verification.

**Verdict:** accepted within the stated complete-current and thermal-cut
scope. No correction was required. This review grants no scoring atom.
The separately frozen compact matrix proof and review remain unchanged.

## 1. Exact reviewed bytes

| Artifact | SHA-256 |
|---|---|
| `negative_mass_actual_current_moments.md` | `71c2ae46c96e708d7595d66c8ce3a7eb2b7d5eaccf724ad49bcfc77e57b7f9dc` |
| `negative_mass_actual_current_sources.json` | `ab3f9a6337b520694e2e5b166f518f0c3ad0604e762fd485e0c10f763af3f970` |

The source registry pins six files at repository commit
`7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`.
I independently recomputed the Git blob hashes and SHA-256 hashes of
all six exact local source copies. The associated receipt records that
check. I read the mass-dependent density and derivative formulas, the
complete short-time lower and upper bounds, the closed inverse forms,
the full-source interpolation and the relevant logarithmic and
half-conjugation estimates. No new interacting integral was evaluated.

## 2. Mass-domain and energy checks

On the claimed interval, the entire canonical spatial matrix lies
between one quarter and twenty-seven quarters. Products over all
unoccupied eigenvalues therefore give the displayed complementary-minor
bounds, including the empty product. Both pairing factors and their
inverses retain their original exponential budget. In particular,

\[
18+6\log4<30,\qquad
18+6\log(27/4)<36<40.
\]

The single-bond derivative price is \(6/(1+m)\), while the original
outgoing-plus-incoming derivative price is \(12/(1+m)\). Their maxima
on this interval are respectively 24 and 48. This distinction is
needed to preserve the published short-time constants; the note makes
it correctly. The complete source maps, coherent adjoint, hopping-factor
cancellation and filled-state overlap introduce no further mass cap.

The inherited lower bound and both complete upper bounds consequently
retain their constants. Their exact ratio has exponent
\(40+200+2000=2240\), and its power of the coupling is \(64N^3\).
The original arc interpolation has coefficient at most \(16/5\)
precisely when \(N\ge36\). Both complete thermal arcs and all four
spinor rows remain in that argument.

For the fundamental half-conjugations, the proof uses the complete
representation inequality for every representation and both coupling
branches, followed by its logarithmic form closure. The spatial average
divides the source energy by \(3N^3\), giving the coefficient
\(16/15\) in equation (12). The auxiliary fundamental index doubles
both the complete column norm and its normalization. The same check
applies to all four orientations in equations (12)–(13).

## 3. New transfer-norm and plaquette calculation

The fully occupied canonical vector is gauge invariant. Creation on
its ket and annihilation on its bra vanish; the complete middle
canonical factor has matrix element one. Therefore its full density
matrix element is exactly one at every spatial gauge field and at
every mass in the interval. In the kinetic-centered transfer, the
normalized constant gauge vector is an exact eigenvector of every
Wilson convolution. Its Rayleigh quotient is consequently
\(\lambda_0^{3N^3}\int v\), as claimed. This is a test of the complete
operator, with no occupation-sector replacement.

The all-link Haar-ball event retains every spatial variable. At radius
\(1/(4\sqrt\beta)\), each four-link plaquette has action at most
\(1/(2\beta)\); each link ball has Haar mass at least
\((1536\beta^{3/2})^{-1}\). These facts give equation (16) exactly.
The original potential-centered transfer is bounded above by
\(\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}v\).
After cancellation of the same convolution factor, the logarithm of
the upper scalar divided by the proved norm lower bound is at most

\[
N^3\left[\frac{39}{2}+6\log(m+7)+3\log1536
 +\frac92\log\beta\right].
\]

Operator monotonicity of the regularized logarithm, followed by the
positive quadratic-form limit, gives equation (18). It does not
require the potential and transfer to commute. Apply it to the same
complete current columns in their original potential-centered
presentation. Translation and spatial cubic covariance give an equal
expectation for each of the \(3N^3\) spatial plaquettes. The arithmetic is

\[
\frac{16}{5}\,2240+\frac{39}{2}=\frac{14375}{2},
\qquad
\frac{16}{5}\,64+\frac92=\frac{2093}{10}.
\]

This verifies equation (19). The exact SU(2) fundamental identity in
the note supplies the additional factor two in equation (20), after
the auxiliary fundamental dimension is included in the denominator.

## 4. Limits and remaining scope

Substitution of exactly \(\beta=4\log N\) gives equations (21)–(22);
their numerators grow at most as \(\log\log N\), and their denominators
as \(\log N\). Both limits are zero. The constants are uniform on the
stated compact mass interval. No uniform claim near mass minus one is
made. The finite-prefix warning is correct: for periods from 36
through 93 the displayed plaquette estimate exceeds the universal
upper bound two.

The new estimates concern multipliers acting on the unchanged complete
current column at the specified thermal cut. They do not compare an
arbitrary changed Ward source to that column, control an ordered
product from a bound for one factor alone, or establish the full
normalized Ward matrix error below one quarter. Consequently they do
not establish the negative interacting endpoint, B08.3.3, or a score
increase. The manuscript states these limitations explicitly and
correctly.
