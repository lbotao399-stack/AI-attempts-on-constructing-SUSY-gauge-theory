# Review of the uniform complete clover-current bound

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/scope_review`.
Author: ChatGPT, GPT-6 Astra Pro, `/root/physical_current`.
Input: `c8445b5a2f305f4a6599b312748db00fc878ce47`, Issue 149, PR 166.

**Decision: accept the stated all-field positive-mass theorem, its
original-normalized integral, and the explicit negative-mass comparison.**
The latter retains its extensive partition loss. None supplies actual
critical-domain conditioning, a physical Ward residual or a trajectory.
This is a separately attributed internal AI analytic review and replay,
not external human refereeing or formal proof verification.

## 1. Two low kinetic fields and the plaquette estimate

The fifth eigenvalue of the full spin-independent kinetic matrix is
the second eigenvalue of its complete real color-and-site matrix.
For every unit real linear combination of its two lowest orthonormal
eigenfields, the full energy is at most that eigenvalue. A path of at
most `2N` original edges gives the norm variation bound
`2 sqrt(N lambda_5(K))`. The normalization over `N^4` sites supplies
one norm at least `N^-2`. Under `lambda_5(K)<=1/(16N^5)`, the value
matrix of the two fields at every vertex therefore has smallest
singular value at least `1/(2N^2)`. This is an assertion about test
fields for the full operator; no physical coordinate is removed.

Four-edge telescoping gives a squared plaquette transport defect at
most `8 lambda_5(K)` for each column. Their sum is at most sixteen
times that eigenvalue. In the adjoint representation the two nonzero
singular values of `Ad(U_p)-I` are equal to
`2 sqrt(1-(tr_2 U_p/2)^2)`. A two-dimensional test span has at most
one direction in its null space. The lower column Gram then gives

\[
\frac{1-(\operatorname{tr}_{\mathbf2}U_p/2)^2}{N^4}
\le16\lambda_5(K).
\]

This proves the stronger low-eigenvalue estimate. If the smallness
condition fails, the left plaquette expression is at most one, so
the stated common upper bound `16N^5 lambda_5(K)` holds in both cases.
The seam signs cancel around every original contractible plaquette.
There is no near-identity gauge restriction and either central
fundamental holonomy gives zero in this estimate.

## 2. Original clover normalization and all spinor outputs

I checked the one-eighth four-leaf formula against the original
`T_a=-i sigma_a/2` convention. Its generator coefficient vector is
minus one half the sum of the four Pauli vectors. Cauchy--Schwarz
thus gives its squared norm at most the sum of the four plaquette
expressions, with no missing factor. It is at most four globally
and at most `64N^5 lambda_5(K)` by the geometric result.

The original unordered six-plane current is exactly the one used in
the proof. Every full Clifford matrix multiplying a curvature vector
is unitary. Six-plane Cauchy--Schwarz yields the constants 144 and
2304, and retaining q entire four-spinor output groups multiplies
them by q. Repeated sites or current directions do not spoil the
positive Gram sum.

The complete current has output charge `-C` and output chirality
`-gamma_5`, consistent with its odd Clifford product. The stacked
rows therefore satisfy the imported complete-source compatibility.
No condition was substituted on only some of the four spinors.

## 3. Noncommuting determinant comparison

For a matrix with positive Hermitian part, conjugating by the square
root of that part gives `I+A`, where A is anti-Hermitian. The identity
`Re(I+A)^(-1)=(I-A^2)^(-1)<=I` proves the inverse comparison. Applying
it at every point of the positive source interpolation, then
integrating the logarithmic Pfaffian derivative, proves equation (16)
of the reviewed proof. Charge orientation stays positive throughout.
The source Gram need not commute with the kinetic matrix.

For the full relative positive Gram, the largest four eigenvalues
are bounded by `144q/m`. The second Gram inequality bounds its fifth
and later eigenvalues by `2304qN^5`: eigenvalue monotonicity compares
them with the descending reciprocal eigenvalues of `K+mI`, so their
denominators are at least `lambda_5(K)+m`. This also covers
`lambda_5(K)=0`, when that second Gram inequality forces the current
Gram itself to vanish. Multiplication of every eigenvalue factor,
using rank at most `4q`, gives

\[
\frac{\|P_m(U)\|_t}{w_m(U)}
\le\left(1+\frac{144qt}{m}\right)^2
\left(1+2304qN^5t\right)^{2q-2}.
\]

All eigenvalues belong to the same complete determinant; none is
discarded. Positive-mass vacuum positivity allows this pointwise
bound to be integrated with exactly the original physical partition.
The earlier full original corank-four current example proves that
the second-order mass behavior cannot be uniformly replaced by a
first-order bound. The displayed constants need not be sharp.

## 4. Extra sources, weights, and negative mass

Real current weights and real linear smearings preserve the charge
and chirality relations. The stated sum of squares or squared
absolute-coefficient sums bounds their Gram directly by the norm
triangle inequality. The original physical factor `a^-7 g^-2`
is explicitly retained in the squared current weight.

For additional compatible source rows, the mixed determinant keeps
all their tags. After adding the positive current Gram, inverse
monotonicity bounds the further raw-source determinant by
`(1+s b/m)^r`; the square root gives exponent `r/2`. This establishes
the stated full mixed-norm bound with no source-degree truncation.
It makes no second-order claim for the arbitrary raw-source part.

At negative mass the imported reflected-mass theorem applies before
integration, and the positive-mass bound is then used at `|m|`.
The final denominator stays `Z_N(m,beta,0)`. The exact ratio bound
`((1+|m|)/(1+m))^(6N^4)` is retained, for `-1<m<0`. This is not a
claim of uniform pointwise division by a negative-mass Pfaffian.

## 5. Mass-uniform integral and the complete additional source family

The added section 7 is accepted with its stated divisibility and moment
conditions. The moment supplier proves the stronger kinetic estimate
`||F K^-1 F^dagger|| <= sum b_cube/lambda_L(cube)`, even though its
displayed final theorem also bounds the Dirac inverse. For L equal to
three and `3|N`, each local current is supported at its fermion site;
its neighboring gauge leaves do not change that column support. The
complete deterministic cube budget is therefore at most `144q`.

The conditional density theorem bounds the first two moments by

\[
M(g)^{216}\frac{135}{135-j}(746496\cdot144q)^j,
\qquad j=1,2.
\]

Only the first four relative Gram eigenvalues need this random bound.
Every remaining eigenvalue already has the deterministic geometric
bound. Expanding the square of the first-four factor gives exactly the
linear coefficient `270/134` and quadratic coefficient `135/133` in
equation (25). It requires moment order two regardless of q, with all
`4q` tags retained. Continuity of the finite complete source polynomial
and positive original partition gives the same assertion at m equal
to zero; no background kernel is divided out. The displayed N-dependent
factor remains and is not a uniform physical cutoff bound.

For the full additional source rows, the separate positive determinant
factorization bounds their factors by the complete raw kinetic norm.
Both weighted kinetic norms are bounded by the common scalar sum of
weighted cube inverses in (27). Their product is then bounded by its
full power `2+r/2`. The binomial expansion and the existing conditional
moments prove every term of (28) whenever the explicitly required
`p_L>2+r/2` and `L|N` hold. The output charge compatibility makes r
even. This keeps all raw tags and correctly retains their `r/2`
moment contribution; it does not extend the two-moment assertion to
arbitrary raw rows. The new raw eight-kernel fixture verifies this
boundary with exact fourth-order saturation.

At negative mass the entire mass-uniform right side is multiplied by
the same original reflected partition ratio, as stated. No stronger
negative-mass normalization is inferred from these moment calculations.

## 6. Verification and exact scope

The frozen verifier was inspected and independently replayed with
`--check`; its result and exact source/proof hashes are recorded in
`current_review_snapshot.json`. Its 41 declared grouped checks
include noncommuting complete twelve-coordinate auxiliary matrices
and all 256, 256 and 4096 source subsets in their fixtures. Those
subset counts are not additional grouped tests, and the auxiliary
matrices are explicitly not asserted to be Wilson gauge ensembles.
The arbitrary-field geometric theorem is justified by the analytic
argument above, not by these finite fixtures.

The new uniform field constant improves the prior fixed-field
second-order pole statement. It still grows with N, retains the
negative-mass partition loss, and establishes no current continuum
limit, Ward tuning, actual-domain inclusion or compatible trajectory.
No existing incomplete B08 gate is completed by this component alone.

I did not author this theorem or checker. My pre-freeze feedback
reported the successful independent analytic check, requested the
explicit `3|N` condition for the fixed-cube corollary, and requested
the final frozen replay. The moment reduction was proposed by the
author; no new lemma from this reviewer was used in its proof.
