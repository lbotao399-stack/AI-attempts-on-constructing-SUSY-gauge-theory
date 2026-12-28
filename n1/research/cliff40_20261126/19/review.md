# Separate internal AI review: complete composite-source analytic ball

Reviewer: OpenAI ChatGPT Codex, separately tasked agent `scope_review`.
Human operator: Guo Shaoyang. This is internal AI review, not human
refereeing or formal verification. Task #153 / cliff40-19, Wilson–Majorana.
Input repository: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.

## Independent derivation

I checked the actual source map in
`n1/research/stage25_20261124/source_transfer_theorem.md`, equations
(8)–(10), (23)–(24), and the complete canonical row estimate in
`n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md`,
equations (6)–(8), at that input SHA.

On the original canonical mass interval |m| <= mu = 1/2592, every
coincident product of d unit canonical coordinate rows has insertion norm
at most H^d, H = sqrt(2/(1-mu)). This includes the full spinor and color
space. For a polynomial P, the sum of coefficient suprema weighted by
H^d is submultiplicative: multiplying exterior monomials produces either
zero or a signed monomial of the summed degree; subsequent collection of
coefficients can only reduce the absolute coefficient sum. Gauge
coefficients must depend only on the spatial links of the insertion slice.

For any ordered source coefficient, first combine every factor at the
same slice into one Grassmann polynomial. Its weighted coefficient sum is
bounded by the product of the individual budgets. Map that entire
polynomial, then apply physical thermal trace Hölder to the distinct
slices. The denominator cancels exactly as Tr_physical(T^Nt), not as an
absolute-Pfaffian integral or a full-Hilbert-space trace.

For even composites P_j with budgets b_j, the commuting Taylor
coefficient with multiindex alpha of the actual exponential insertion is
bounded by product_j b_j^alpha_j / alpha_j!. Summing at radii rho_j gives
exp(L), where L = sum rho_j b_j. The constant external coefficient is one.
Thus the deviation from one has coefficient norm <= exp(L)-1. In the
complete weighted Taylor algebra the geometric inverse converges when
L < log(2), with norm <= 1/(2-exp(L)). Multiplication by an additional
ordered physical word of budget B gives the normalized bound
B exp(L)/(2-exp(L)). This argument retains every coefficient and every
coincident contact; it is not an approximation to a mapped operator
exponential.

## Independently checked negative control

Take the source theorem's one-mode coherent fixture, rescaled to the
canonical density F = diag(b,1), b=3, with four thermal factors. Let
P=bar(psi) psi. The exact Grassmann identity is P^2=0. Its complete map is
P_hat = -|0><0|/b. Consequently the actual source ratio is

    Tr(F^4 (I+t P_hat))/Tr(F^4) = 1 - (27/82)t.

Replacing the complete coincident map of exp(tP) by exp(t P_hat) would
instead generate the spurious quadratic coefficient 9/164. Also
hat(bar(psi) psi) - hat(bar(psi)) hat(psi) = -I/3.
I computed these fractions with Python's standard-library Fraction:

    exact source coefficient [t]=-27/82; [t^2]=0
    naive mapped exponential [t^2]=9/164: rejected
    coincident contact map difference=-I/3

This is an auxiliary coherent-algebra check of the inherited identity,
not an original four-dimensional Wilson counterexample and not evidence
against integrability of the actual physical hierarchy.

## Scope findings

The bounded analytic-ball theorem is correct under the stated source
class. It packages a completion and normalized-source reweighting
consequence of existing fixed-degree bounds; it does not improve the
underlying physical row estimate. All mass and field normalizations must
remain those of the cited canonical source map.

The constants are independent of volume at bounded total source budget,
but this does not say that a spatially extensive source has bounded budget.
All physical powers of lattice spacing, coupling and smearing coefficients
remain in the budgets. No proof shows those budgets remain bounded for the
full prescribed fixed-physical-resolution hierarchy as the cutoff grows.
Temporal clovers, arbitrary link coefficients spanning several time slices,
and generated conditional histories are not admitted by this argument
without a further physical-word representation. A uniform bound does not
prove a thermodynamic or continuum limit exists. Relative Taylor
integrability is not a total-variation bound for the signed gauge law.

The work therefore supplies a bounded source family on the original
signed mass window, but leaves the all-depth C14/#153 acceptance open.
No scientific status change is justified. No Lean build or formal theorem
has been supplied by this review.

## Final author-text inspection

I subsequently inspected the author README and proof, including the
normalized quotient, logarithm and derivative estimates, source examples,
and the declared limitations. The text matches the bounded theorem above.
The mass polynomial has six disjoint even coherent pairs. Its square
has binomial(6,2)=15 distinct unordered products, each with coefficient
2, giving exactly the stated sufficient budget 30 H^4; its seventh
power vanishes. For the literal physical mass smear, a^4 times the two
field factors a^(-3/2) gives coefficient a f(ax). Summing its absolute
values on a nonzero fixed smooth four-dimensional support grows as
a^(-3), correctly identified as a failure of this majorant, not a
lower bound or physical hierarchy counterexample.

One minor precision was sent to the author: a zero source radius
gives a seminorm rather than a norm on the full Taylor algebra; omit
zero-radius variables or restrict to positive radii before the Banach
algebra argument. No scientific estimate depends on that convention.

Inspected `README.md` SHA-256: `61f42dc9cf0cdf800d617b9e787215a81679cc3b9afa2a9da9428f84f9ab2df0`.

Inspected `proof.md` SHA-256: `a1d77fb42e5f79b4bffad9ada52f0465c773a3ccac3f357016e0bbeacad28bb3`.


## Independent execution of the author replay

Executed from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/19/verify.py
```

Actual output (exit code 0):

```text
PASS: 135 full-spin/color mass/quartic coefficients; 192 subset coefficients; 27 normalized quotient coefficients; 3 negative controls.
Finite fixture only; analytic theorem and physical-resolution limitations are in proof.md.
```

I inspected the exterior multiplication sign: it counts each left
generator greater than a right generator, rejects repeated generators,
and takes the top coefficient only after the full product. The six
charge pairs represent M=-lambda^T C lambda/2 after a signed coordinate
permutation; using the same Pf(C) orientation cancels the coordinate
Jacobian. The six-pair top power has coefficient 6!, so the oriented
vacuum is d^6. On the stated one-site identity-link thermal fixture,
spatial shifts are +I and both temporal shifts are -I. Gamma terms
cancel in each pair, giving D=m+4-3+1=m+2 on all twelve coordinates.
This checks the stated degenerate stencil, not a nondegenerate lattice
or gauge integration.

Independently, for s=0 the exact source polynomial is
F(t)=(1+t/d)^6 and the normalized mass insertion is
F'(t)/F(t)=6/(d+t). These give the script's binomial coefficients
and all 27 quotient coefficients, including the alternating denominator
responses beyond the finite numerator degree. Mixed mass/quartic
coefficients count r+2s of the six pairs, hence equal
6!/[(6-r-2s)! r! s! d^(r+2s)] when r+2s<=6 and zero otherwise.
The implemented expected values agree with this independent count.

The zero-radius precision is now corrected in the author proof.
Updated inspected proof SHA-256: `10f73f55bcedba84824f5e4a78889afe9ef6c52c7675d45176c5f88fe64a88c7`.

Executed verifier SHA-256: `c3fb197413988500a363dd3903bca84d05258426c3c18a668bc7fdd6d9ff1aa8`.

No substantive blocker remains for a draft PR at this bounded scope.
