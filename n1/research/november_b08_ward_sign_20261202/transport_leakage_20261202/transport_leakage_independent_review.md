# Distinct review of actual transport leakage and the original colour–fermion contraction

2 December 2026. Task `cliff40-16`, Issue 150, original Wilson–Majorana
B08.3.3, PR292. Human operator: 李博滔 / Li Botao. Distinct mathematical,
source and acceptance reviewer: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/null_reader_review`. The principal spectral author is
`/root/null_reader_algebra`; the principal contraction author is
`/root/transverse_physical_bound`. The reviewer authored only the separate
independent finite checker and the diagnostic discussed below. This is
an internal AI review, not an external human review or a Lean certificate.

## 1. Disposition and immutable scope

**Accepted within the stated physical and mathematical scope.** The
spectral theorem now bounds the actual electric transport leakage using
the original four-reader Gram and neighboring-clock readings. The
contraction theorem evaluates the original complete colour–Majorana
contraction, identifies its spatially shifted source before the coherent
map, and proves an actual marked two-arc upper bound with the original
period and physical partition. These are stronger statements than the
preceding auxiliary tensor estimate.

The contraction theorem also bounds the whole original-clock magnetic
heavy residual, including its spatial-density and curvature interference.
Neither theorem supplies a sufficiently small bound for the whole
interacting transverse heavy residual at every prescribed cutoff. The
original reader-slope condition and the remaining complete source
comparison still prevent B08.3.3 closure. No scoring change is supported.

The scientific input is PR292 commit
`4c0b7dd456020c8b721e2b034e493e4e83934808`. The final spectral proof is
[spectral_transport_leakage.md](spectral_transport_leakage.md), SHA-256
`fbe9bc6951233273a82f00916b35028e3d7b73d04bdb81806794a4ac0f81f020`.
The final physical proof is
[original_color_fermion_contraction.md](original_color_fermion_contraction.md),
SHA-256 `226f6ca9a31659eb3891e6687a90533d20a8b1cfb9d949120a152eb841a33846`. The adjacent
[review audit](transport_leakage_review_audit.json) binds all final proof,
verifier, receipt and source-manifest bytes.

## 2. Actual spectral leakage

The complete-density supplier's two original coherent blocks combine
into the spectral theorem's equation (6),

\[
\frac{-2(\lambda_r^2-\lambda_s^2)I
      -3\lambda_r\lambda_s\gamma_0}
     {2(\lambda_r^2+\lambda_s^2)+5\lambda_r\lambda_s}.
\]

The transfer eigenvalues are positive and both original thermal arcs
remain. This matrix is applied after the actual colour/direction
contraction, not to an auxiliary fundamental tensor. It commutes with
the original reader weight, whose coefficients remain fixed at the
original clock. The derivative multiplier is exactly
`(lambda_r^2-lambda_s^2)/(2 lambda_r lambda_s)` in that same marked norm.

The uniform denominator bound is applied to the entire squared
numerator before using the integrated exact null pairing. The cross term
then vanishes, giving the proved current-normalized leakage square
bounded by the smaller of

\[
W,\qquad
\frac{16}{81}\|\partial_0^c\chi\|_{\mathrm{Ward}}^2+\frac W9.
\]

Retaining a varying denominator on that cross term would not justify
the same cancellation. The final proof explicitly avoids that mistake.

At equal eigenvalues the spectral multiplier is `-gamma_0/3`; its
action on the null reader includes `-chi/3`, which generally survives
the subtraction. The spectral theorem retains that current component.
The derivative comparison constant

\[
\frac83(3-2\sqrt2)
\]

is correct and sharp for the stated uniform spectral comparison. The
nonnegative difference in equation (11) is exactly the displayed square,
and equality occurs for `lambda_r/lambda_s=sqrt(2)` in one block, with
the reversed pair in the other. Equal eigenvalues are handled by the
non-divided inequality. The form-domain qualification is explicit.

The current subtraction square is exactly

\[
W-\frac{[G_+c_1+(\partial_0^c c_1)c_2]^2}{W}.
\]

Thus equation (14) contains only original readings. The direct electric
application (14a)–(14c) uses the correct complex column sum
`[G_+H+(partial_0^c c_1)G]_(11)+[G_+H+(partial_0^c c_1)G]_(21)`.
Its input source is `chi^E`; no extra `gamma_0` is introduced to obtain
a preferred determinant formula. The complete transverse electric
square and its actual interference terms remain in (14c).

The correlated electric/spatial null terms in (16)–(17) are exact:
their coefficient of the current transverse part is the reading of
`2 Phi-chi^E` divided by `3W`, whereas the sharp derivative error uses
the reading of `chi^E+Phi` divided by `W`. Both coefficients may be
complex. This preserves the correlation of the original two sources.

After multiplication by the actual heavy centered-average coefficient,
the transported null source is exactly
`gamma_0 partial_0^c chi+3 chi/4`. Its complete transverse square is

\[
\|\partial_0^c\chi\|_{\mathrm{Ward}}^2+\frac9{16}W
-\frac{\left\{-[G_+^2-(\partial_0^c c_1)^2]
 +\frac34[G_+c_1+(\partial_0^c c_1)c_2]\right\}^2}{W}.
\]

The sign and the coefficient `9/16` check. The spatial contributions
in both coherent blocks cancel their explicit original partners before
estimating a norm. Substitution of the entire force identity returns
the original heavy electric mark. The proof correctly describes this
as an exact rearrangement; it does not infer smallness from that
substitution. Its last sign criterion remains conditional on a proved
complete decomposition and a sufficiently small remaining norm.

A separate direct-sign follow-up was derived by
`/root/null_reader_algebra` and checked by this reviewer. With all
operators and pairings in the preceding original weighted space,

\[
\frac{P}{Z_N^2}
=\frac12\operatorname{Re}\left\langle\chi,Q\gamma_0
\left[
\left(\partial_0^c+\frac34\gamma_0\right)\chi^E
-\left(\partial_0^c-\frac34\gamma_0\right)\chi^B
\right]\right\rangle-\frac38W.
\]

The complete pairing in this display must be less than `3W/4` to
prove negativity. Joint substitution of the complete density identity
and the concurrent original magnetic-clock identity returns the same
two heavy marks, so it proves no new sign. Moreover, the actual electric
spectral multiplier vanishes at eigenvalue ratio `1/2` in the positive
native block and `2` in the negative native block. An inverse coercivity
estimate from the force back to electric orientation cannot be inferred
from its upper bounds. This follow-up is a scope check, not a modification
of either frozen principal proof.

The semidefinite reader boundary is treated in the seminorm quotient
with `W>0`. No division by a vanishing slope gap occurs. Neighboring
clock values in the derivative square use the original fixed reader
coefficients; the actual shortest squared-trace arc exponent is eight,
while its unsquared Hilbert–Schmidt factor can have exponent four.

## 3. Original colour contraction, source ordering and marked placement

The exact canonical change uses `F_m^can=L L^dagger` and the complete
normalized annihilation row `B_m^(-1/2)c`, with the original creator
order as its adjoint. The pairing exponential commutes with annihilators,
so it cancels from this balanced linear row. It remains in the entire
density, transfer and thermal arcs. A differentiated full density is
not replaced by the derivative of the balanced row.

The original real spatial curvature coefficients and
`(i sigma_l)epsilon=epsilon overline(i sigma_l)` give both complete
coherent blocks. Their summed CAR square is exactly

\[
\sum_a(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a
=\sum_a\widehat{\chi^B}_a(\widehat{\chi^B}_a)^\dagger
=2\sum_{i<j}F_{ij}^T B_m^{-1}F_{ij}\ I.
\]

The matrix `B_m^(-1)` retains all site and colour entries. Cross-plane
terms cancel through the complete spin trace, not through omission of
an output. The original colour normalization gives
`sum_k(F_ij^k)^2=4 tr_2(F_ij^dagger F_ij)/2`. With
`I/2<=B_m<=13I/2`, the constants in (7) are correct: `4/13` and `4`
in adjoint coefficient units, and the upper factor `16` in the stated
fundamental norm.

The complete coefficient contact comparisons are thirteen for a full
orthogonal spatial transport, fifty-two for its forward difference and
thirteen for its centered difference. The spatial Wilson comparison is
thirty-six because `W_s` commutes with `B_m=(1/2)I+W_s` and
`0<=W_s<=6I`. None of these contact comparisons asserts the same
ratio of two separated marked norms.

The exact original Ward-weighted contact retains a scalar-plus-number
quadratic. The `gamma_0` part does not disappear by taking a colour
trace. The two operator endpoints in (11), or the exact weighted
quadratic in (10), remain. A left spatial `gamma_l` swaps the two reader
weights. No hidden division by `G_+-|partial_0^c c_1|` occurs.

The spatial source reindexing is a polynomial equality before the
coherent map: the full real adjoint shift moves from the gluino to the
curvature inside the same colour contraction. The whole periodic
spatial sum is essential. The forward and backward product-rule terms
cancel because their complete coefficient products both equal
`2I-T_l-T_l^dagger`. A nonconstant spatial test produces additional
terms. A temporal clover or temporally shifted gluino still requires its
multi-slice strip; it is not converted to a single-slice CAR source.

The literal original magnetic mark is verified against the complete
source-plane theorem, equation (5): in the same canonical frame it is
`T widehat(chi^B)_a T`. The full colour contraction is completed before
restricting to the physical Hilbert space. No physical projection is
inserted between separately coloured factors.

Combining adjacent powers gives the true period-`N` two-arc trace.
Its positive spectral sum is log convex. At `t=N/3`, the two endpoint
powers are exactly `2/3` and `1/3`; the reflected coherent adjunction
reverses the sign of the `gamma_0` coefficient at the second endpoint.
In the unweighted case both endpoints are the same original trace of
`2 T^N sum_(i<j) F_ij^T B_m^(-1) F_ij`. The scalar is never commuted
through an intervening transfer, and the divisor remains `N^3 Z_N`.
These endpoints are Hilbert-space operator products; they are not
asserted to be the coherent image of a coincident Grassmann product.

Each complete four-leaf clover has fundamental norm at most one.
Summing all three planes and all sites gives the actual unweighted
marked bounds **48** for the magnetic source, orthogonal coefficient
transport or centered coefficient difference, and **192** for a
forward difference. For the spatial Wilson coefficient,
`2w^2/(1/2+w)<=144/13` on `0<=w<=6`, so its marked bound is
**1728/13**. These constants include the original `N^3 Z_N`
normalization. They are absolute marked-current readings, not ratios
to the full-current signal `W` or the electric determinant scale.

The final equations (17)–(18) go further: the original derivative
multiplier is `sinh(log(lambda_r/lambda_s))`. Each original arc is at
least twelve, so both eigenvalue orderings are bounded by the scalar
maximum

\[
\max_{0\le x\le1}\frac14x^{10}(1-x^2)^2
=\frac{3125}{823543},\qquad x^2=\frac57.
\]

The two complete contact endpoints then give

\[
\|\partial_0^c\chi^B\|_t^2\le\frac{300000}{823543},\qquad
\left\|\partial_0^c\chi^B-\frac34\gamma_0\chi^B\right\|_{t,Q}^2
\le\bigl(G_++|\partial_0^c c_1|\bigr)
\left(\sqrt{\frac{300000}{823543}}+3\sqrt3\right)^2.
\]

The newly imported original magnetic-clock identity identifies this as
an absolute bound on the whole spatial-density and transported-curvature
combination, with its interference retained. It does not require separate
bounds on those two constituents. The derivation still does not divide
by or lower-bound the full-current signal, so it supplies no new relative
absorption estimate.

## 4. Independent exact checker and a complete-trace boundary test

[verify_original_contraction_independently.py](verify_original_contraction_independently.py)
was written independently and imports no author verifier. Its frozen
[receipt](original_contraction_independent_receipt.json) records **300
exact assertions**. The first fixture retains all six canonical modes
and all 64 states, a real non-diagonal number matrix, complex Gaussian
pairing and a noncommuting full density tangent. It reconstructs the
literal coherent curvature source before balancing, both original
creator/annihilator orders, all four outputs and three complete clovers
with all eight oriented terms each. The differentiated contraction
retains **2,592 nonzero three-occupation-changing matrix entries**.

The checker also retains all 64 states in complete two-arc traces at
`N=36,39,48,96`, with `t=N/3` and the same ordinary partition. It tests
the actual weighted endpoint inequality and the exact reflected weight.
An independent nine-dimensional periodic site/colour calculation keeps
all three sites and all three colours in the spatial polynomial identity;
it also verifies that nonconstant spatial smearing cannot be discarded.

The full diagonal canonical Gaussian fixture makes the contact boundary
precise. Take the site–colour number matrix `diag(1,13/2,1/2)`, retain
both canonical spins, and use unit curvature coefficient vectors in the
first and second colour directions. An exact real orthogonal coefficient
rotation relates them, while the number matrix is held fixed. Their
contact square ratio is `13/2`, within the proved factor thirteen. Their
full separated-source ratio is instead exactly

\[
\frac{13}{2}\left[
 \left(\frac{13}{2}\right)^{N/3}-1
 +\left(\frac{13}{2}\right)^{-N/3}\right]>13
\quad(3\mid N,\ N\ge36).
\]

Every state and both coherent orientations are included in this identity.
It disproves an inference from the contact factor to the same separated
ratio. It is a consistent finite Gaussian diagnostic, not a Wilson
counterexample. The coefficient rotation is not a simultaneous gauge
transformation, and the fixture assigns no physical Ward-slope premise.

The spectral author checker was rerun independently: **1,500 exact
assertions passed** on 28 complete four-state native fixtures, including
four semidefinite weights, 28 nonreal integrated coefficients and 7,168
independent ordered history pairs. Twelve finite cases exercise the
conditional absorption with a nonzero coefficient. Its inherited fixture
utilities are pinned; prior assertions were not invoked or recounted.

The physical author checker was also rerun independently: **254 exact
assertions passed**, including its ten immutable-source byte, SHA-256
and Git-blob audits. Both independent author-checker replays are
byte-identical to their final author receipts. Together with the
separate reviewer implementation, the distinct final total is

\[
1500+254+300=\boxed{2054}.
\]

Only the three distinct final implementations are counted. Repeated
executions and developmental runs are excluded. No full interacting
gauge integral or new Lean verification was performed.

## 5. Immutable sources, concurrent scope and current acceptance

Both manifests were independently audited against full GitHub bytes at
their exact commits. All **16 manifest entries**, representing **15
immutable addresses and 14 distinct Git blobs**, match their local
source-cache bytes, byte counts, SHA-256 values and Git-blob hashes.
The density supplier occurs unchanged at two commit addresses. The
source map, canonical response, real adjoint shift, clover normalization,
source-plane mark and coherent temporal adjunction were read at the
specific equations used above. The November calibration declarations
retain the same marked and unmarked density discipline; no QCD mass
theorem is imported.

The live branch subsequently added `initial_transverse_clock` at
`b598450bd1cd74a22597e4b5b17528f2383b9962`. Its three scientific notes
were independently fetched and checked in a bounded source-scope audit.
The magnetic-clock note is also an explicit immutable premise of the
final physical theorem and is counted once among the source addresses.
The actual initial-clock bound is finite but its displayed constants
are too large for the sign comparison. The compact-margin statement is
expressly about the complete ordered leading coefficient and supplies
no uniform transfer to `beta=4 log N`. The magnetic clock identity
retains its commutator, curvature and rooted spatial terms. The present
packet proves their whole absolute estimate, while a sufficiently small
relative estimate remains unpaid. Their broader proof replays were not repeated
or counted here. These concurrent results do not close the remaining
sufficient-smallness requirement of the present packet.

Current main is
`496b64b7c802cf87e13431a8b22630ea45a352a2`. Its ledger and assessment
were independently fetched: blobs
`054ebaff99a26dfeb422657887209afeaa043915` and
`e253fdda1645619f74d8a6841bd0f99ff0d7bf1a` are exactly the already
reviewed map1.5.0 bytes. The reviewed score is now present on main:

\[
\boxed{1012/25=40.48.}
\]

B08.3.3 remains open for its `1/25` credit. It requires the complete
original physical negative signal on the one prescribed family at every
required cutoff, or a complete equivalent original B08.3 construction.
The new leakage and marked-source bounds do not establish that sign.
B08.3.6 already has its `1/50` credit for the complete current supplier;
the present stronger estimates do not create a duplicate award.

The review changes no acceptance clause, route, ledger flag or score.
The coordinator owns live branch preservation, ownership and publication
checks; the reviewer made no remote mutation.
