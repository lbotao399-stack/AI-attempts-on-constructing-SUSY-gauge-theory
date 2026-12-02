# Distinct review of the native reader slope and spin-frame correction

2 December 2026. Task `cliff40-16`, Issue 150, original Wilson–Majorana
B08.3.3, PR292 input `36a8350b928c93aa84a1be1c319dff7405d2d341`.
Human operator: 李博滔 / Li Botao. Distinct mathematical, source and
acceptance reviewer: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/null_reader_review`. The principal slope author is
`/root/null_reader_algebra`, with the original-clock lower bound supplied
by `/root`. The principal frame-correction author is
`/root/transverse_physical_bound`. The reviewer separately authored the
complete finite diagnostic and its checker. This is an internal AI
review, not external human refereeing or formal verification.

## 1. Disposition

**Accepted within the stated mathematical and physical scope.** The
complete physical reader slope is now proved strictly positive at
`m=-1/2`, `beta=4 log N`, `t=N/3`, for every `3|N`, `N>=36`:

\[
\boxed{
-\partial_0^c c_2
\ge\frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}{2c_2}>0.}
\]

The proof extends an existing physical strictness argument by checking
its real-link and complex-test domains at the negative endpoint. It
also gives a midpoint derivative lower form, an exact finite sum of
complete commutator squares, and an explicit bound on any negative
part of the stronger two-reader slope. Its proof does not assume the
positive Ward spin weight and does not use the four-reader Gram floor.

The separate correction identifies and repairs a real spin-frame error
in the earlier four-reader proof. The same complete Gram floor and
energy constants are recovered by two native adjunction tests. The
erroneous pointwise orthogonality assertion is not retained as a premise.

The actual physical sign of
`G_+-|partial_0^c c_1|` remains unproved. The complete original Ward
numerator is also unproved at the lower search boundary. Consequently
B08.3.3 remains open and the reviewed score stays `1012/25=40.48`.

The final principal proofs are
[spectral_reader_slope.md](spectral_reader_slope.md), SHA-256
`68d609530d6b39d078bc29d4ef0ffd760112eaacb452d95050c5c78ac81554ed`, and
[native_reader_frame_correction.md](native_reader_frame_correction.md),
SHA-256 `b4063b71adf4ec6e29e07797162735e3ba70348044faf7bee86887800631e2b3`. The adjacent
[review audit](reader_slope_review_audit.json) binds their final proof,
verifier, manifest and receipt bytes, the separate reviewer diagnostic,
and the immutable source and acceptance records.

## 2. Physical slope: domains, signs and normalization

The complete original coherent adjunction is unitary on the entire
four-output spinor and reverses the `gamma_0` readout. The native source
and native Clifford matrices are used together. It follows that the
two ordered orientations of each unequal transfer pair have the same
ordinary square and opposite `gamma_0` square. The donor's complete
folding therefore retains `b_j>=|a_j|`, both hyperbolic terms, all
degeneracies, and zero transition energies. The centered difference
has multiplier `sinh(E_j)`, with no continuum replacement.

The source theorem's positive transfer and its neighboring-clock
convergence justify the full sums. In particular, the terms needed
for the unsigned product comparison are controlled by the actual
`t-1` and `t+1` traces; no spectral cutoff or state deletion is used.
The original period and divisor `N^3 Z_N` remain throughout.

### 2.1 Extension of the inherited physical pole witness

The strictness donor is `strict_physical_wronskian.md`, Git blob
`34f54280596bfc1cf3ee0f00cae5a18413ee9939` at
`7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`. Its printed mass cap is
small, but its full argument uses the inequalities `0<kappa<1/6`
and `4+2m>2`, alongside positive beta and complete source adjunction.
At the requested mass these conditions are exactly

\[
\kappa=\frac17,\qquad
\frac17I\preceq B\preceq\frac{13}{7}I,\qquad
4+2m=3>2.
\]

The real full Gaussian density is smooth, strictly positive and
boundedly invertible on the compact link domain. The Wilson
convolution is smooth and injective. Its strictly positive character
coefficients also supply the exact finite-polynomial preimage used
by the physical test. None of these steps needs the older small mass
cap after the displayed inequalities have been checked.

I read the donor's entire physical polynomial construction and its
full-mode pole calculation. At this endpoint the positive complex
root is exactly

\[
z=\frac{1+\sqrt5}{2},\qquad z^2+z^{-2}=3.
\]

The two charged zero-momentum factors have a simple zero; all other
original charged modes and the neutral colour remain regular. The
complete four-leaf derivative, based Polyakov factor and both charged
colours give precisely the residue in the new proof's equation (9).
Its coefficient is `sqrt(5)/(7N^3 log N)` times the displayed positive
difference of the two golden-ratio powers. The original output spinor
and both canonical input labels remain.

The test polynomial vanishes on the homogeneous flat complex family.
This makes every multiplication remainder vanish on that test, including
the full density derivative and cubic terms. Those terms are not removed
from the operator. The coherent creation-order vacuum matrix element is
evaluated as zero; the annihilation-order pole survives. Smooth physical
vector equality on real links extends pointwise by full Haar support,
and the one-variable identity theorem then contradicts the holomorphic
Wilson-convolution image. No physical contour or probability law is
continued to complex links.

The inherited spectral equality classification requires only the same
full adjunction, positive injective transfer and convergent neighboring
traces. It remains valid at the endpoint. The pole contradiction excludes
every equality intertwiner, including its zero-energy case. It therefore
proves both `[T,T_chi]!=0` and strict original `W>0`. This is a domain
extension of the attributed earlier proof, not a newly invented pole
method. The complex residue is not converted into an unsupported
numerical lower bound for a real physical Hilbert-space norm.

### 2.2 The new lower bounds

The root's original-clock product identity has the correct coefficient.
After combining the two ordered terms for each unequal energy pair,

\[
\begin{aligned}
c_2G_+&-
\left(\sum_i b_i\sinh(hE_i)\right)
\left(\sum_j b_j\sinh E_j\cosh(hE_j)\right)\\
&=\sum_{E_i<E_j}b_i b_j(\sinh E_j-\sinh E_i)
             \sinh\bigl(h(E_j-E_i)\bigr)\ge0.
\end{aligned}
\]

There is no extra factor one half. The cone then gives
`|c_1 partial_0^c c_1|<=c_2 G_+`, hence `W<=2c_2 G_+`.
The independent strictness proof supplies positive `W` and `c_2`,
so division proves the claimed endpoint bound without presupposing
the sign of `G_+` or of the Ward matrix.

The midpoint inequality follows from `sinh(hE)>=h sinh(E)` for
`h=N/6>=6`. The exact four-step marked derivative is
`[T^2,T_chi]/2`, and both surrounding squared-trace exponents are
`N/2-4`. Its norm is the complete sum `sum_j b_j sinh(E_j)^2`.
For odd N the midpoint is correctly identified as an auxiliary
positive functional-calculus form, while the physical Ward clock
remains the original integer `t=N/3`. The neighboring-value factor
`N/24` in equation (16) is correct.

The finite commutator identity also has its exact `1/4` coefficient
and every original transfer step. It first symmetrizes complete
ordered pairs using adjunction. The scalar identity

\[
\begin{aligned}
&(\lambda_r^2-\lambda_s^2)
 (\lambda_r^{N-2t}-\lambda_s^{N-2t})\\
&=(\lambda_r-\lambda_s)^2\left[
\lambda_r^{N-2t}+\lambda_s^{N-2t}
+2\sum_{j=1}^{N-2t-1}\lambda_r^{N-2t-j}\lambda_s^j\right].
\end{aligned}
\]

This gives its endpoint coefficients one and its interior coefficients
two. Equal
eigenvalues vanish without division. All surrounding powers are
positive on the required cutoff family; in each squared trace they
total `N-6`, and the two full commutator marks supply the remaining
six steps. No inverse-transfer estimate is used.

### 2.3 The stronger reader weight

The sharp scalar maximum of `sinh(E) exp(-hE)` occurs at
`tanh(E)=1/h`. Its exact value is

\[
\frac6{N+6}\left(\frac{N-6}{N+6}\right)^{(N-6)/12}.
\]

The full double sum proves
`c_2(N/2)^2<=c_2(t)^2-c_1(t)^2`, including equal energies and zero
energies. Both versions of the signed-slope lower bound therefore
check, and the stated original-clock version introduces no new
source norm. The right side can be negative. No positivity of the
two native spin-weight eigenvalues follows from this estimate or
from strict `W`.

## 3. Exact correction of the four-reader proof

The earlier four-reader note displayed offdiagonal `gamma_0` but
retained the unrotated native filled-state coherent column. Those
two displayed formulas do not belong to the same spin frame. In
particular the claimed orthogonality of an original filled-state
source and its `gamma_0` transform is false. The same mismatch
affected the earlier displayed electric/magnetic mixed test
coefficient. This review identified the discrepancy and checked
the principal author's replacement argument.

In the actual native frame, every electric `gamma_0 gamma_i` is
offdiagonal and every magnetic Clifford plane is diagonal. The
entire adjoint electric source on the filled-state test occupies
the negative native output rows; the entire magnetic source occupies
the positive rows. This applies to all higher-hole terms and the
complete differentiated density. Thus the filled-state vector for
the four original coefficients depends exactly on
`(v_1-v_3,v_2+v_4)`.

The two original scalar diagonal overlap estimates are unchanged.
The native mixed test product is zero before gauge integration,
because its output supports are disjoint. Both the inverse auxiliary
test and the second full Cauchy vector scale with the squared norm
of that same coefficient pair. Squaring the overlap twice and
dividing by those two complete budgets leaves precisely one power
of its squared coefficient norm. When the pair is zero the lower
bound is trivial and no division is made.

Complete coherent adjunction sends the four coefficients to their
conjugates with signs `(+,+,-,-)` and preserves the full physical
Hilbert–Schmidt norm. Repeating the same native test therefore
controls `(v_1+v_3,v_2-v_4)`. Their two squared pair norms average
to the original complete four-coefficient square. This proves the
repaired short-time constant with no factor loss:

\[
2^{-124}N^{-18}e^{-2160N^3}\beta^{-80N^3}.
\]

The full upper and inverse-form estimates were independent of the
incorrect orthogonality. The unchanged two-arc Jensen calculation
therefore restores the exact quantitative floor
`exp(-2640N^4) beta^(-80N^4)` and its original energy constants.
The historical proof text remains intact. The coordinator added
explicit correction notices to the two live proof files, and this
review checked both notices and exact preservation of their prior
text. The immutable source bytes still name the pre-notice versions.
The new correction states exactly which proof step is replaced. It does not turn current
coercivity into a derivative sign.

## 4. Executed checks and independent diagnostic

Both author checkers were independently rerun and their final receipts
are byte-identical to the author receipts. The slope verifier passes
**1,151 exact assertions** on nineteen full native four-state fixtures,
including six odd-period midpoint fixtures and 4,864 independent
ordered history pairs. The frame verifier passes **370 exact assertions**
on three complete noncommuting six-mode Gaussian densities, all 64 Fock
states and the entire 192-dimensional skew differential fixture. It
retains both coherent orders, all four output rows, complete density
derivatives and every higher-hole term.

The separately written
[independent native checker](verify_native_reader_independently.py)
passes **369 exact assertions**. Its
[diagnostic note](native_reader_independent_diagnostic.md) gives the
complete formulas; its [receipt](native_reader_independent_receipt.json)
binds the executed code and four source inputs. It imports no author
checker.

All six canonical modes, all 64 Fock states, all four output rows,
all three spatial planes and all three colours remain. The checker
uses all 4096 ordered state pairs in each full trace, its original
ordinary partition and both marked arcs. The native source and its
Clifford matrices are transformed together. Six complex coefficient
tests verify the corrected filled-state combinations and full-adjoint
norm equality, including zero first-test pairs.

The twelve complete thermal fixtures use `N=36,39,42,60` and three
nonzero electric coefficients. Every fixture has strict `G_+`, strict
original Wronskian and a strictly positive full four-reader Gram, verified by its four leading
principal minors through Sylvester's criterion. Eight have positive Ward spin weight and four have an indefinite
weight. The exact smallest-eigenvalue threshold is retained in the
diagnostic's equation (6). These are consistent finite native
Gaussian fixtures, not the interacting Wilson gauge family and not
counterexamples to a physical endpoint sign. They show exactly why
the new physical scalar strictness result cannot be promoted to
matrix positivity without another argument.

The distinct final total is

\[
1151+370+369=\boxed{1890}.
\]

The total includes supporting Clifford/CAR identities and source-integrity
assertions executed by the three new independently implemented programs.
It counts assertions, not new theorems. Repeat executions, superseded
developmental runs, and separate donor or concurrent programs are
excluded. No unrestricted interacting gauge integral or new Lean
verification was performed.

## 5. Immutable source and unchanged acceptance review

The three manifests contain **14 entries**, representing **13 immutable
commit-path addresses and ten distinct Git blobs**. I independently
verified each full remote byte sequence against the local immutable
cache, byte count, SHA-256 and Git-blob hash. Repeated source blobs at
different commits are identified rather than counted as new science.
The exact pole, spectral-cone, coherent-order, native-frame and two-Cauchy
source passages used above were read. The November calibration input
supplies normalization discipline only; it is not a transferred QCD
critical-mass theorem or a new Lean verification.

I also fetched the live PR268 head
`0a33959f9ac0ab3aa15087d94336e31a5c81d864` and performed a bounded
scope read of four potentially relevant slope notes. The off-resonant
CAR fixture and current-conditioned mass-response note concern signed
mass derivatives and their missing contact alignment. The signed
singular-band note retains original cofactors at a different mass
endpoint. The older compact conditional-slope note concerns a retained
first-block scalar condition near zero mass and explicitly distinguishes
it from the physical finite-time Ward condition. None proves the actual
negative-endpoint spin-weight comparison. Their exact file addresses
and hashes are recorded separately as boundary reads; no theorem from
them is silently imported.

The publication parent advanced concurrently to
`c10364a0abfb281db807ac599dd32e61ef0a7814`, while the scientific input
of the present proofs remains `36a8350b928c93aa84a1be1c319dff7405d2d341`.
I read the new opposite-cut packet README, complete centered-density
pairing note and compact opposite-cut test in a bounded source-scope
review. The signed density forms expressly assume the stronger positive
Ward weight. Restoring the heavy prefactor gives norm
`1+|lambda_r-lambda_s|/[3(lambda_r+lambda_s)]`, which removes the
subunit contraction. The two complete compact tests are leading-coefficient
calculations at periods 36 and 96; they do not prove the interacting
finite-coupling comparison. These concurrent results do not close the
remaining sign condition when combined with the present scalar
strictness result. Their source bytes are recorded separately, and
their replay counts are excluded. The coordinator preserves all 36
new concurrent files. The merged parent README preserves its complete
c103 input and appends the present summary; I checked that preservation
and the summary's theorem/acceptance scope.

Current main is `496b64b7c802cf87e13431a8b22630ea45a352a2`.
The map1.5.0 ledger and assessment have unchanged blobs
`054ebaff99a26dfeb422657887209afeaa043915` and
`e253fdda1645619f74d8a6841bd0f99ff0d7bf1a`. The reviewed score is
`1012/25=40.48`. The old physical strictness result is appropriately
credited as an imported argument with a new verified endpoint domain;
it is not counted as new independent method or duplicate milestone.

B08.3.3 still requires the complete original negative Ward numerator
on the same prescribed coupling family at every required cutoff, or
a full equivalent original construction. Its `1/25` credit is unpaid.
B08.3.6 already has its complete-current normalization credit; repairing
its supplier and obtaining a stronger scalar slope does not award it
again. No acceptance text, route, ledger flag or score is changed.
The coordinator handles live ownership, preservation, correction
notices and publication. This reviewer made no remote mutation.
