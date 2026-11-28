# Whole-packet acceptance review: negative endpoint and exact Haar certificates

Human operator: Li Botao. Scope reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/acceptance_audit`. Issue 149, `cliff40-15`, original Wilson–Majorana
B08.3. This is an internal AI review, not external human refereeing or
formal proof-system verification.

Scientific input: `e06af0b4708af246e463acf8083d2d8bc79492e5`.
Publication base observed during this continuation:
`292281db6a504abbd983c7c327ad70231bd6afeb`, tree
`c403dbcba0cc241a2904839f924fc1643383d138`.
The exact base tree is pinned by the coordinator's input receipt;
no prospective output commit is asserted here.

**Decision: the packet proves substantive complete-field estimates and
a finite-regulator sign-certificate equivalence. It supplies no actual
integrated Ward sign or mass witness. No B08.3 leaf is completed, and
the reviewed score remains 2021/50 = 40.42.**

This review was written after reading the actual new proofs. Its accepted
file hashes and later checker receipts are recorded in
`packet_scope_review_receipt.json`. The root coordinator performs a
separate publication-preservation check before advancing the shared
branch.

## 1. Review independence

| Component | Substantive author or contributor | Distinct analytic review used |
|---|---|---|
| Full negative-mass gap, temporal inverse, complete cubic insertion, all conditional mass derivatives | `ward_mass` | `acceptance_audit`, complete analytic review and independent word-algebra check |
| Complete raw-source norms and seam comparison, original-link response, conditional current bound | `root`; stronger directional winding argument from `integrated_tuning` | `acceptance_audit` for the root material; `ward_mass` for the complete theorem including the stronger stencil |
| Complete source-norm mass-response extension | `acceptance_audit`, developed with `root` | `ward_mass`, separately attributed whole-proof review |
| Exact full-history weighted Haar certificate and fixed-regulator completeness | `integrated_tuning` | `root`, complete analytic review and actual checker replay |

The present scope reviewer does not independently approve their own
mass-response contribution. Its mathematical acceptance uses the
distinct `ward_mass` review. The stronger winding argument likewise
has a noncontributing reviewer. Imported source identities retain
their earlier authorship and stated domains.

## 2. Accepted new statements

### Complete original negative-endpoint estimates

On the full original gauge fields satisfying

\[
\max_p\|I-U_p\|\le1/311040,
\]

the literal full Wilson square gives

\[
D_W(-1)^\dagger D_W(-1)
\ge\left(1-48\max_p\|I-U_p\|\right)I.
\]

It follows at the original endpoint that

\[
\|D_W(-1/2592)^{-1}\|\le4320.
\]

The companion temporal bounds retain the complete matrix, both thermal
orientations and every intermediate coordinate. The complete cubic
breaking insertion has the explicit prefactor

\[
18432+29859840g^2,
\]

with all twelve direction/color terms and all three Wick pairings.
Its r-th conditional bare-mass response has the exact stated enlarged
factor \((r+1)!\). These are full fieldwise estimates on the stated
event; their validity does not assume its probability or the sign
of its Pfaffian.

### Every raw source coefficient and exponentially small seam response

The full norm includes every original weighted source subset and obeys

\[
0\le t\le\frac1{4320N^2}
\quad\Longrightarrow\quad
\|P_m(U)\|_t\le e^3|w_m(U)|.
\]

Here t is the inherited raw-source weight; the original current
separation remains N/3. All sixteen comparison spin structures
retain the same complete original coordinate space. The exact
same-direction double-hop cancellations improve the logarithmic
seam comparison to

\[
\left|\log
\frac{\|P_{m,\sigma}(U)\|_t}{\|P_{m,\sigma'}(U)\|_t}\right|
\le207366N^3
\left(\frac{34559}{34561}\right)^N
\]

for every t\ge0. The mass and single-link response estimates have
the same ratio to the power N−1, with the full stated coefficients
1791642240N^4 and 1194428160. The absence of a volume factor in the
single-link result comes from a rank bound on that insertion, not
from a restriction of the full inverse or source space.

The original signed physical normalization remains explicit after
integrating these estimates. The ratio of the restricted absolute
Pfaffian integral to the signed partition is not replaced by one.
No phase comparison or full-law equivalence is inferred.

### Certificates that retain integration cancellations

The new weighted Haar identity uses the full original compact gauge
variables, with all fermionic Pfaffians and minors retained inside
the exact polynomial kernel. Two independent histories compute the
original numerator or determinant. Four independent histories are
required for the square expression

\[
(\eta/N)^2\widehat\delta^{\,2}-P^2.
\]

At every fixed finite regulator, strict positivity of its complete
integral is equivalent to existence of a rational polynomial
weighted-divergence correction with a strict all-configuration
lower bound. The proof solves an auxiliary elliptic equation on
the entire compact product of link groups and approximates its
smooth solution with polynomial derivatives. This auxiliary
ellipticity is not a physical mass-gap assumption.

The complete sign-changing auxiliary example verifies that such a
certificate can use exact integration cancellations even when its
uncorrected kernel is negative on an open set. It is explicitly an
engineered insertion. It is not the original Ward numerator and
does not supply its sign.

The exact finite-regulator certificate search halts if and only if
the requested strict integrated sign holds. This is a conditional
completeness theorem. It gives neither a physical positive mean
nor a regulator-uniform degree bound. The manuscript correctly
retains that distinction.

## 3. Every open leaf against its original acceptance

| Original leaf | Entire required new statement | What is still absent |
|---|---|---|
| B08.3.3, 5/100 | Strict negative complete integrated numerator on the lower sides of one verified simultaneous family, or a complete alternative original tuning theorem | No original negative-side integrated certificate or other complete physical sign argument |
| B08.3.4, 5/100 | Strict positive complete integrated numerator on the ordered upper sides of that same family, or a complete alternative original tuning theorem | No original positive-side integrated certificate; fieldwise inverse or source-norm estimates do not orient the numerator |
| B08.3.5, 8/100 | Actual admitted masses on the required cutoffs and coupling, with exact original zero or the complete quantified N-scaled residual limit | No certificate for the original four-history residual at an actual mass, and no proof of witnesses at every sufficiently large required cutoff |

The alternative discharge clause is assessed explicitly. If the
four-history method were to prove the full original residual
construction, every child would be discharged without requiring
endpoint signs, exact roots, uniqueness, a nonzero tuning slope,
or uniformly bounded mixing. The present equivalence does not
produce that construction. Its proof assumes the strict mean
whose existence is precisely the unresolved question.

No fixed-field identity is integrated as though its quotient were
the physical quotient. No finite-source norm is identified with
the complete signed physical current signal. The full cubic
defect remains, including where the original integrated Ward
identity is used.

## 4. Coupling, domains and later obligations

The current task and original condition permit one fixed positive
K_0 in \(g_N^2=K_0/\log N\). The earlier choice K_0=1 is one
application, not a newly imposed restriction. A smaller fixed
constant is allowed, but it must be the same in every required
mass and coupling statement. Any prescribed physical output
coupling also remains unchanged.

The explicit eventual admission and finite-prefix issue for the
older conditioning rectangle are recorded in
`unchanged_scope_and_running_constant.md`. No proof above uses
that rectangle outside its declared domain. Making K_0 small
does not by itself overcome a missing actual-current comparison
or convert a finite-cutoff positive-mean assumption into a theorem.

The fixed smooth-field gap does not apply automatically to an
unknown mass sequence tending to zero. If its threshold is made
to shrink with that sequence, its original signed-law probability
and complementary source contribution require new estimates.

B08.4 retains the compatible interacting trajectory and additive
tuning. B08.5 retains critical locality, the full physical-source
domain and identification of the soft-mass coefficient. The new
raw norm and conditional current estimates do not establish either.
They also do not complete C14, C15 or E07, whose actual critical
domains, next-input theorem or full physical defect limit are
absent here. No native-route or general-theta credit is inferred.

## 5. Accounting and verification scope

The accepted map, criteria, all earlier credit and both assessment
files remain unchanged. The arithmetic is

\[
\boxed{\frac{2021}{50}+0=40.42<40.50.}
\]

One complete sign leaf would give 40.47; both would give 40.52.
A complete original B08.3 construction would discharge all three
remaining leaves and give 40.60. No arbitrary fractional award or
new subdivision is introduced to reach the requested number.

The exact scientific replays, frozen hashes and separate reviews
are recorded in the component and packet receipts. Source hashes,
bookkeeping tests, duplicate replays and internal assertion counts
are not new analytic proof obligations. Passing repository
validation certifies its stated consistency checks only.

No full original N=36 Majorana/gauge integral was executed in
this packet, no actual physical sign certificate was returned,
and no tuned mass was constructed. Those statements preserve
the distinction between the rigorous new bounded results and
the unchanged remaining research goal.
