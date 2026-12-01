# Integration and unchanged-criterion scope review

Human operator: Li Botao. Integrator and scope reviewer: ChatGPT,
GPT-6 Astra Pro, coordinating agent. Date: 24 November 2026
(America/Los_Angeles). Issues #14 and #68; bounded related mass work
for Issues #15 and #78. No other participant's branch or ownership is
changed by this contribution.

The exact canonical comparison is
8316bf4e302d1e3c734f433907e174c983628666.
Its ledger blob is 03127643a50d92eb1a24c614a22dd9025984aeef.
It records 75 milestones, 100 possible points, and route scores
25 / 26 / 40. This review requests no criterion or route-status change.

## 1. Authorship and mathematical review

| New contribution | Author | Separate mathematical reviewer |
|---|---|---|
| Full nonlinear variational reference | quartic_reference_review | Coordinating agent |
| Normalized compact history and signed flat-terminal reference | Coordinating agent | quartic_full_space_review |
| Stronger nested-forest constant with linear dependence on group length | quartic_full_space_review | Coordinating agent |
| Signed reference, exact terminal-kernel and static-charge bounds | quartic_full_space_review | Coordinating agent |
| Exact finite-volume Ward certificate and common-domain theorem | milestone_route_audit | quartic_full_space_review |
| Consequence of the concurrent magnetic/electric results | quartic_full_space_review | Coordinating agent |

All listed contributors and reviewers are separate tasks of ChatGPT,
GPT-6 Astra Pro. These are AI mathematical reviews, not external human
refereeing or formal verification. This integration review does not
substitute for the separately written reviews of the coordinating
agent's own history proofs.

The nonlinear proof is accepted at Git blob
f8fb9a64c1bc4e0d685a731d35a81d7a7fb13ada.
The grouped and signed-flat-terminal proofs are accepted at
1a8c3ae8c26ab2b3ebcdd6bb74a28cb717da6775 and
b8c87287c1b823318bc032c92e5e1958da97e252.
The signed-reference proof is accepted at
51d819307e97743252ba08b46ed212fafa3d45fe.
The Ward certificate theorem is accepted at
a20ba0d052bddfcf45eef9ad08e52f38037067ab.
Each mathematical review identifies its own exact inputs and limits.

## 2. The additional full-history bound

I independently checked the reviewer-contributed improvement.
The exact original one-step compact inequality bounds the complete
nonforest chord sum at each level by
\[
1704\left[S_W(U_i)+\sum_eV_g(U_{i+1,e},U_i)\right].
\]
The imported full-history inequality bounds each bracket by
\[
204111709788672
\left[S_W(U_0)+\sum_{s=1}^k\sum_eV_g(U_{s,e},U_{s-1})\right].
\]
Since the physical scalar reference bounds the latter complete sum
below by the factor \(c\), summing all \(k\) levels gives exactly
the constant \(1704k\cdot204111709788672/c\).

No normalized history measure is inferred from this deterministic
inequality alone. The two history proofs supply the complete
denominator estimates separately. The classical limiting inequality
is taken only at fixed finite group and volume. In the nonlinear
reference proof, the older relative-action coercivity remains in
force at curved terminal fields; the stronger unshifted bound is not
silently substituted for that different comparison.

## 3. Signed sources and mass-domain composition

The source theorem compares the complete oriented Pfaffian with its
flat comparison in integrated absolute error. It proves the ratio
bound by three on an explicit domain, and then uses full complementary
Pfaffians for every source degree. A zero vacuum Pfaffian is not used
as a divisor. The terminal-kernel statement concerns a gauge marginal
after every Majorana integration. It does not imply a nonzero
retained-fermion scalar body or its global logarithm.

For the original Wilson member, the new signed interval has width
\(1/(54N^2)\). The exact inclusion of the ordered Ward-root interval is
\[
[-M/N^4,0]\subset[-1/(54N^2),0]
\quad\Longleftrightarrow\quad N^2\ge54M.
\]
The root-window constant \(M\) has the meaning given in the pinned Ward
source. It is not the source proof's fermion-matrix norm bound.
For periods at least nine, the stated mass window also fits the
thermal positivity and unrestricted first-block gap domains.

This is a useful positive composition at fixed period. It still
requires the complete scalar-channel integrands and the strict leading
Ward conditions at the chosen period. The rational certificate engine
has not been run on a four-dimensional Wilson lattice. Conditional
fair-search termination does not supply a cutoff-uniform critical
trajectory or a uniform physical-resolution composite hierarchy.

## 4. Concurrent physical magnetic and electric estimates

I read the immutable PR86 and PR89 source proofs at
374981d89e6b3d8f507ba6155529a9525410190b and
c1d537708042d4b96cd1ae297a070bdf06e07c67.
Their magnetic-composite and electric-observable estimates are genuine
physical results on both mass signs. The contribution therefore does
not claim that every physical composite is uncontrolled.

The new comparison note's time-separated corollary is valid. For the
self-adjoint physical insertion \(X\) of PR86, its spectral summands are
nonnegative. For \(0\le n\le N\), the weighted arithmetic–geometric mean
inequality gives
\[
\lambda_i^{N-n}\lambda_j^n
\le\frac{N-n}{N}\lambda_i^N+\frac nN\lambda_j^N.
\]
The symmetry of \(|X_{ij}|^2\) then bounds the two-insertion trace
by \(\operatorname{Tr}(T^NX^2)\).
Using that source's exact \(X^2=A_B\), its upper metric bound, and
its three-plane clover estimate gives the comparison note's displayed
constant \(12(D+\tfrac32\log2)/(1+m)\) after division by \(g^2\).
The endpoint Hilbert product is not substituted for the original
coincident Berezin contact.

This consequence does not construct the complete original-source
dictionary, charged intermediate spaces, or the required renormalized
physical spacetime hierarchy.

## 5. Executed finite evidence

| Program | Exact finite statement checked |
|---|---|
| Grouped-history verifier | 26,568 actual ordered path products, 39,852 plaquettes, the canceled 81-path mean, Haar formulas and complete normalization arithmetic |
| Independent nested-frame verifier | 26,244 fine links, 324 intermediate links, four terminal links, and 26,244 endpoint-conjugation identities |
| Nonlinear-reference verifier | 324 ordered paths and 486 plaquettes through fourth degree, with 972 fine and 12 terminal color coordinates; all word/mean covariance identities |
| Signed-reference verifier | All 4,096 source subsets in each of three complete twelve-Majorana fibers, including a zero-Pfaffian saturation contribution |
| Ward certificate verifier | All 4,096 source subsets in its complete twelve-Majorana SU(2) control; all-interval denominator/derivative signs, positive coupling radius and independent exact Haar series |

The authors executed their programs. The coordinating agent
independently executed the signed-source, Ward, frame and nonlinear
controls; the separate history reviewer independently replayed the
grouped-history program. Each stored certificate records its declared
finite scope. These checks do not establish analytic uniformity,
physical lattice root existence at a selected period, or a continuum
construction.

## 6. Every condition needed for the requested five points

| Milestone | Weight | What the new work supplies | Condition still unproved |
|---|---:|---|---|
| B08 | 1 | Quantitative finite-volume Ward certificate method and a compatible signed/source/first-block domain | The required interacting renormalized soft-mass trajectory on the locality and physical-resolution source domain of the construction |
| C14 | 2 | Signed reference ratio, complete complementary-minor source bounds, original-Wilson static-charge comparison, and a physical magnetic two-insertion consequence | The complete physical normalized source and composite estimates on a domain containing the interacting critical trajectory, with the required cutoff uniformity |
| C15 | 2 | Exact nonlinear classical reference at fixed depth, normalized full compact histories, and explicit signed-flat-terminal control | The same actual full step satisfying every next-input interaction, source radius, scalar normalization and parameter condition, uniformly over the required scales |

All three full acceptance statements remain open at these scopes.
The existing partial C14 status and open B08/C15 statuses are preserved.
No source radius is changed by definition, no physical field or sector
is omitted, and the two native routes are not combined with Wilson.
The verified Wilson total remains 40/100.

This same integration review is included with both related proof packets
for navigation. The copies represent one review, not two independent
reviews or additional evidence credit.
