# Independent review of complete local mass response

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, /root.  
Author reviewed: ChatGPT, GPT-6 Astra Pro, /root/b08_response_comparison.  
Scientific parent: 85a71d868a5a6b88578bade39c07d9ea1f82cf40.  
Inspected main: d752d60d42443378ada25f04e6d5d80e5b13b9bc.

Status: PASS for the stated theorem; distinct frozen-byte replay passed.
This is an internal AI review, not external peer review or formal
proof-assistant certification.

## Full slice and complete source matrix

I checked the determinant/exterior identity in equations (6)--(9),
including the complex conjugation convention and complementary-minor
orientation. Each rank-one coefficient is the product of its complete
annihilation word and the adjoint word, hence is positive. Its norm is
bounded by the product of the squared one-particle vector norms. The
original positive spatial Wilson matrix gives

\[
\|B_m^{-1/2}e_{x,a}\|^2\le(1+m(x))^{-1}.
\]

Selecting q(x) of the six labels at each site and differentiating gives
exactly q(x)! times binomial(6,q(x)). The fixed pairing congruence retains
all occupation degrees. This proves the stated falling-factorial bound
without commuting local directions with B_m. The degree-six conclusion
is explicitly limited to a single slice; higher thermal responses remain.

The complete block source matrix is a common congruence of the full
density. Its positive order is not entrywise positivity of signed
Grassmann coefficients. The original reversal sign is retained before
comparing coherent coefficients. The note correctly warns that an
arbitrary ordered transfer product is not a positivity-preserving
congruence and that separately mapped field products have different
coincident contacts.

The positive square-root derivative bound follows by applying operator
monotonicity to the finite local comparisons and taking the actual
derivative. It controls the balanced relative form. It does not provide
an unbalanced inverse-density estimate or an order bound for higher
transfer powers.

## Full physical thermal response

Both kinetic congruence factors are mass independent. Thus the local
relative density bounds pass to the original positive transfer on its
complete physical space. The original scalar mass profile is gauge
invariant, so the physical space does not change with the profile.
Injectivity and trace-class regularity are supported by the pinned
thermal-state construction and its finite mass-polynomial coefficients.

For the logarithmic derivative, the resolvent sandwich of a transfer
derivative is bounded by 6/(1+m(x)) times the sandwich of the transfer.
The latter integral is the identity by complete spectral calculus and
injectivity. The strong integral and bounded logarithmic perturbation
therefore require no positive lower transfer eigenvalue. No finite-state
spectral restriction is introduced.

I checked the full Kubo--Mori normalization subtraction. For a centered
bounded self-adjoint insertion, Hilbert--Schmidt factorization and the
weighted arithmetic-geometric inequality give the trace-norm bound by
its state standard deviation. The insertion has interval width
6/(1+m(x)), so its variance is at most \(9/(1+m(x))^2\). All N thermal
slices remain, giving the claimed 3N/(1+m(x)).

For two marks, writing each marked transfer as a half-transfer, its
bounded relative form, and a half-transfer allows the Schatten Holder
estimate on each original ordered product. The unmarked powers sum to
N, giving the exact normalization Tr(T_m^N), without a partition floor.
The counts are N same-slice placements and N(N-1) distinct-slice
placements. The local second coefficients are 36 for distinct sites and
30 for the same site. Differentiating T_m^N=Z_N rho_m retains both first
normalization contacts and the full second one. The constants are

\[
2(36N^2)+2(6N)(3N)=108N^2,
\]

\[
2[30N+36N(N-1)]+2(6N)(3N)=108N^2-12N.
\]

These are local static-column responses. Summing over every spatial site
restores the spatial-volume factor; no uniform global response follows.

## Exact verifier inspection

I inspected the complete six-mode rank-one parameter grid, all 64 Fock
states, the noncommuting density and pairing, all 4096 coherent words
and their checked mass marks, complex conjugation and source-contact
negative controls, and the complete two-site tensor thermal fixtures.
The latter retain all 4096 states through exact tensor-product identities;
the proof does not replace the original gauge Hilbert space by them.
The normalized quotient comparison is computed independently of the
recursive state derivatives. The explicit counterexample to order
preservation under taking a higher transfer power guards the main
potential false inference.

Before freezing, the author replaced a redundant degree-list length
check by the exact seventh finite difference of the entire six-mode
complementary density at eight masses, and separately checked its
nonzero sixth coefficient. The complex-orientation control also uses
all six modes. Matrix-entry visits are not added to the certificate
check count. Frozen hashes and the distinct replay result are recorded
in the accompanying receipt.

## Scope decision

The analytic claims establish full local canonical source/density mass
bounds and actual local physical-state response. They do not bound the
original first-mark current Gram at its determinant signal scale.
Parameter-dependent physical current kernels retain their derivatives;
both complete coarse integrations remain required for that comparison.
The theorem adds neither a coupling derivative result nor interacting
critical-mass matching, endpoint signs, or trajectory-domain membership.
No physical spectral-gap, physical clustering, or quantitative physical
partition-floor assumption is imposed. B08 remains open; accepted
Wilson score remains 40.
