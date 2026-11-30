# Source and acceptance review of the conditional and two-mass calculations

30 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/conditional_scope`.
Input PR #239: `68306a29bb3d471f80a9a26ea6eef71748582087`,
tree `861cfa68c2399b576c5045c969661a8b6559d950`.

**Bounded decision:** the displayed conditional estimate and complete
two-mass source comparison preserve the original physical problem.
Neither gives an evaluated signed endpoint or determinant margin.
The reviewed score remains `1011/25=40.44`; the original admissible
small-ratio alternative remains unproved.

## Contributions and independence

This reviewer authored `signed/complete_conditional_signed_scope.md`
and suggested the auxiliary inequality
\(\sinh E\coth(tE/2)\le\cosh E\) used in conditional equation
(14). This is contributor verification of that auxiliary statement,
not an independent review of it. The full-current conditional
decomposition and its main equation (11) were independently derived
by `/root/conditional_gap` before this review. This reviewer did not
author those formulas or their checker.

For the mass component, this reviewer requested explicit retention of
the actual-current denominator difference, an absolute endpoint anchor,
and the precise transfer representation in which the imported thermal
mass order is proved. The first two were already part of the author's
planned calculation. This source-scope review does not claim independent
authorship of corrections suggested during review. Distinct primary
analytic reviews are supplied by the other component authors. All are
internal AI reviews; no external human or proof-assistant certification
is asserted. This review introduces zero method groups.

## 1. Complete conditional law and exact signed decomposition

Conditional equations (3)–(5) reproduce the inherited four physical
rows by direct multiplication of each positive current weight with its
displayed multiplier. The primary law includes all ordered
equal-eigenvalue transitions in the actual \(c_2\) divisor. Both
derivative multipliers vanish at zero gap, so the formulas do not need
a gap cutoff or a definition of \(\coth(0)\).

The complete transfer/parity basis is the inherited unitary change on
every \(\{p,-p\}\) orbit. It retains the whole physical Hilbert
space. The gamma-zero ratio is \(+1\) or \(-1\) on positive
current weight, with the same value for the complete electric
transition spinor. This signs neither the electric/current ratio nor
the difference of its two conditional parity means.

In equation (6), expanding both between-gap covariances cancels their
product-of-means terms exactly. What remains is precisely the two
independent products in (5) plus the full within-gap source covariance.
Equation (7) follows by multiplying the two parity probabilities:
the coefficient is \(2\Pr(+1\mid E)\Pr(-1\mid E)\), with the
positive-class electric mean minus the negative-class mean. Conditioning
on both labels sets the within-class covariance to zero because its
first argument is constant; the covariance between those classes is
still (7). No transitionwise sign or independence hypothesis enters.

## 2. Review of the actual-current relative estimate

The two exact current moments in conditional equation (10) agree:

\[
\cosh(tE/2)\sinh^2E
=\frac{\cosh((t/2+2)E)+\cosh((t/2-2)E)-2\cosh(tE/2)}4.
\]

At the fixed original \(N,m,g_N\), the center separation is
\(t=N/3\). The two neighboring separations therefore give exactly
the displayed temporal factors. The identity leaves the current
partition and marks fixed. All ordered zero-gap contributions cancel
from the second-difference numerator and remain in its \(c_2(t)\)
denominator. The exponents at both neighboring separations remain in
the original finite trace domain for every declared \(N\ge36\).

The first factor in (11) is the complete mean of \(\sinh^2E\)
times the conditional variance of the gamma-zero sign. The second
factor is the full electric Gram divided by \(c_2\), minus the
complete mean of the squared gap-conditional electric mean. Its
nonnegativity follows in two steps: full-spinor Cauchy–Schwarz at
each nonzero-current transition, then the exact conditional variance
identity. The Gram contains every electric-only transition at zero
current. These contributions are absent from the scalar ratio's
second moment, so the first line of (9) is an inequality, as stated.
It must not be promoted to equality.

Conditional Cauchy–Schwarz first, followed by Cauchy–Schwarz in the
complete gap sum, gives exactly the product in (11), including its
external factor \(G_+/c_2\). Thus the bound is at the original
physical signal and survives small gaps. It supplies an unevaluated
relative bound for the conditional term only. The two signed
between-gap terms in (6) remain, and neither their sign nor domination
over (11) has been proved on the physical mass window.

The auxiliary derivative law has density
\(\sinh E\tanh(tE/2)/(G_+/c_2)\) relative to the primary law.
It depends only on the gap. Therefore its conditional parity
probabilities and source means agree with the primary ones at each
positive gap. The factor \((G_+/c_2)^2\) in (13) is necessary.
Equation (14) gives finite second moments from original neighboring
current traces and the complete electric derivative norm; it does
not give a uniform small bound.

## 3. Weighted history mismatch and determinant

Conditional equations (15)–(17) retain two independent histories,
their gamma-zero weight and the exact difference of the two gap
squares. At a fixed gap,

\[
(\lambda_r-\lambda_s)^2
=4\lambda_r\lambda_s\sinh^2(E_{rs}/2).
\]

The conditional geometric factor \(\lambda_r\lambda_s\) need
not have equal means in the two parity classes. The physical equation
\(P=0\) constrains a different electric covariance and does not
cancel this term. No absolute coefficient estimate is substituted for
this signed pairing.

The inherited determinant identity remains

\[
\delta=\frac{W(A+C)}{G_+}+\frac{c_1P}{Z_N^2G_+},
\qquad
P=0\Longrightarrow
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac{W}{c_2^2}\frac{A+C}{G_+}.
\]

The conditional calculations do not prove that the complete signed
electric mean is nonzero on this actual zero set. Strict positivity
of \(W\) alone supplies no quantitative physical margin. Either
sign of the mean is admissible if its required absolute margin is
established; positive electric–magnetic interference is not required.

## 4. Complete two-mass source scope

Mass equations (3)–(4) keep the full propagator product and the
oriented Pfaffian-density difference together. Direct multiplication
of the symmetric product difference gives both terms with coefficient
\(1/2\), including the minus sign of the resolvent product. The
original source contraction is applied to their sum, with the original
probe, gamma-zero functional and both electric boundary pieces.

The finite scalar-source sum (7) follows from the complete Grassmann
exponential with \(12N^4\) generators and terminates by nilpotence.
It retains every original complementary Pfaffian polynomial at singular
endpoints. Only the sum in (4) has the asserted polynomial continuation;
no separate continuation of its density and inverse terms is assumed.
The cofactor form (8) also multiplies out without a Pfaffian division.

The inherited two-slice center operation leaves the adjoint fermion
matrix, scalar insertion and complete probe invariant, while retaining
the electric odd and magnetic even rows at both masses. Thus it
commutes with the full finite polynomial difference. In (9), each of
the four inherited antisymmetric source products contributes two mass
responses. The coefficient \(1/4\) is the inherited \(1/2\)
times the symmetric product-difference \(1/2\). The four signs and
both complete histories are unchanged.

Cross-mass products in this exact telescoping are algebraic factors;
each actual endpoint numerator still uses one common mass in its two
histories. The normalized comparison (10) retains the difference of
the two actual \(\widehat c_2^2\) denominators. Its integrated
form (11) contains four complete scalar-inserted source products and
the actual-current normalization contact. The latter vanishes at
\(P=0\); the four source products do not.

The Ward source sum (12) is correctly imposed after complete gauge
and fermion integration, not at fixed gauge field. Summing its full
scalar contact gives the Ward row at the second mass in (13).
Its derivative cancels the apparent bare Wronskian slope. The
imported positive thermal mass order belongs to its stated
\(K^{1/2}vF_m^{\mathrm{can}}K^{1/2}\) representation and does not
sign the complete inserted words or permit a mass-dependent change
of representation to transfer that differential order without its
source and derivative terms.

## 5. Unchanged acceptance decision

The first missing physical comparisons are the signed between-gap
terms against the actual conditional Gram bound, the full signed
two-mass source integral with an absolute endpoint anchor, and the
electric mean at actual zeros. A sign for a mass difference alone
does not prove opposite endpoint signs. A conditional theorem over
an empty or merely hypothetical zero set is not actual admissible
tuning.

The alternative remains the original regular-set criterion
\(N|P/\widehat\delta|\to0\): every positive physical precision
must be met at all sufficiently large required cutoffs, with verified
mass domains, the prescribed coupling data and the actual choices or
effective selection data needed by the construction. No new rate,
uniqueness, positive slope, bounded mixing, fixed endpoints or
transfer gap is imposed. A common zero requires its complete
vanishing-order and nearby-regular analysis; it is not itself an
admissible root.

The finite programs check their stated algebraic fixtures and source
identities. They do not assign physical transfer data, estimate the
interacting source integrals or establish the required asymptotic
quantifiers. The canonical ledger and direct Ward lane remain
unchanged. Exact reviewed file bindings are recorded separately in
`conditional_scope_review.json`.
