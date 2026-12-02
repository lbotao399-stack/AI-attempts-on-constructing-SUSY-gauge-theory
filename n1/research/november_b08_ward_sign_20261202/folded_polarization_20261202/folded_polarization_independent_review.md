# Independent mathematical, source and acceptance review

2 December 2026. Task cliff40-16, Issue 150, original Wilson–Majorana
B08; existing PR292. Human operator: 李博滔 / Li Botao.
Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, /root/null_reader_review.

**Status: PASS_WITH_UNCHANGED_ACCEPTANCE.** I accept the bounded claims in
[the complete folded-reader theorem](midpoint_folded_ward_bound.md),
[the folded-polarization theorem](folded_polarization.md), and
[the native source calculation](native_source_polarization.md).
The new original-current relative reader estimate is an actual theorem
on the stated negative-endpoint family. The sufficient full residual
comparison remains unproved; this packet does not close an existing
unpaid scoring gate.

Scientific input:
cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a.
Instruction and assessment main:
496b64b7c802cf87e13431a8b22630ea45a352a2.
Publication parent:
a71504f1fa804ea6d253277eee4e7a2974a13168.
The scientific source pins remain unchanged when the concurrent
publication parent is preserved.

This is an internal AI review, not external human refereeing or proof-assistant
verification. I contributed the ordinary three-reader Gram candidate in
Section 2 of the folded-reader theorem. Its distinct mathematical review is
by /root/transverse_physical_bound; I do not treat this note as independent
acceptance of my own contribution. I independently reviewed the other
authors' full folding, parity, variance, native-source and magnetic-bound
calculations. The review audit records exact frozen bytes and executed
replays.

## 1. Original family and positive baseline

Every statement uses

\[
m=-\frac12,\qquad \beta=4\log N,\qquad 3\mid N,\quad N\ge36,
\qquad t=N/3.
\]

The original signed partition, physical transfer, four spinor outputs,
all clover leaves, both coherent orders and independent trace histories
are preserved. The inherited
[native slope theorem](../reader_slope_20261202/spectral_reader_slope.md)
supplies

\[
c_2>|c_1|,\qquad
W=c_2G_++c_1\partial_0^cc_1>0,\qquad
G_+\ge\frac{W}{2c_2}>0.
\]

It does not supply positivity of the entire Ward spin matrix. The new
folding proof does not assume that stronger premise.

Common four-step padding is correct: a two-step mark becomes
\(TT_\Phi T\), while its centered derivative is
\([T^2,T_\Phi]/2\). The trace exponents decrease from two to four, so
the original total period and divisor \(N^3Z_N\) are unchanged.
The derivative is the exact lattice centered derivative throughout.

## 2. Original-clock fold: sign, domain and complex pairings

I independently derived the ordered-pair calculation behind equations
(13)–(18) of the folded-reader theorem. With its existing folded variables
\(h=N/6\) and \(E=\log(\lambda_r/\lambda_s)\), the bounded coefficient is

\[
G_+I-(\partial_0^cc_1)\tanh(hE)\gamma_0,\qquad
\tanh(hE)=
\frac{\lambda_r^{N/3}-\lambda_s^{N/3}}
     {\lambda_r^{N/3}+\lambda_s^{N/3}}.
\]

The original negative sign in the folded coefficient \(a_j\) is essential.
For complete sources with the same native adjunction, reversing a pair
complex-conjugates its ordinary contraction and negative-conjugates its
gamma-zero contraction. Their real weighted sum contains

\[
G_+\cosh(hE)I-(\partial_0^cc_1)\sinh(hE)\gamma_0.
\]

The bounded coefficient multiplied by the original-clock cosine weight
gives precisely this expression. Thus the equality in (14) is an equality
of the original **real** Ward functional. It is not an unrestricted
complex equality.

The denominator in the displayed ratio is positive for every ordered
pair; its modulus is at most one, and its equal-eigenvalue value is zero.
The induced full marked Hilbert-space multiplier has norm at most
\(G_++|\partial_0^cc_1|\). No lower energy gap, bounded inverse transfer,
source replacement or removed state enters this argument.

The exact squared norm is

\[
\begin{aligned}
&[G_+^2+(\partial_0^cc_1)^2]c_2
 +2G_+(\partial_0^cc_1)c_1
 -(\partial_0^cc_1)^2\sum_j\frac{b_j}{\cosh(hE_j)}.
\end{aligned}
\]

The complete last sum is strictly positive, but its subtracted multiple
vanishes when \(\partial_0^cc_1=0\). The final proof correctly states this
qualification. Cauchy–Schwarz gives its lower bound
\(c_2(N/2)^2/c_2(t)\); the proof also retains the independent lower bound
\(c_2-hG_+\).

For the two particular self-readouts, every forward contraction is real.
Consequently the reader pairs with the complete original current to
exactly \(W\), and with \(\gamma_0\partial_0^c\chi\) to the complex zero

\[
G_+(\partial_0^cc_1)-(\partial_0^cc_1)G_+=0.
\]

This establishes the null identity needed by the Hermitian Gram argument;
vanishing of a real part alone would not suffice. General original-clock
mixed contractions can be nonreal and remain intact.

## 3. Actual current-relative reader bound

The strengthened bound (18a)–(18d) is accepted. The complete physical
parity basis retains both states of every generic momentum orbit, every
parity class and every repeated positive energy. One must not combine
opposite parity transitions at a common energy before using
\(a_j/b_j=\pm1\). Equal-energy states retain their full ordinary weight
with zero signed variables.

With the proof's complete positive weights \(b_j\cosh(hE_j)\), its first
signed variable is the function \(\tanh(h\operatorname{arsinh}x)\) of its
second. The exact derivative satisfies

\[
0<
\frac{h}{\sqrt{1+x^2}\cosh^2(h\operatorname{arsinh}x)}
\le h.
\]

Comparing each complete pair of independent histories therefore bounds
the variance by \(h\) times its covariance. Those two full expressions
are respectively

\[
c_2^2-c_1^2-c_2\sum_j\frac{b_j}{\cosh(hE_j)}
\quad\hbox{and}\quad W.
\]

This proves the two-sided nonnegative estimate in (18c), including all
zero-energy weight and without a spectral cutoff. Multiplying the exact
reader norm by \(c_2\) and subtracting \(W^2\) yields precisely
\((\partial_0^cc_1)^2\) times that variance. Hence

\[
\boxed{
\frac{W^2}{c_2}
\le\|\text{complete bounded folded reader}\|_t^2
\le
\frac{W[W+(N/6)(\partial_0^cc_1)^2]}{c_2}.}
\]

This is actual original-current relative control at every required
cutoff. It does not require a positive Ward spin matrix, an unproved
positive signed derivative form, or conversion through a reference
partition. The complete scalars \(G_+\) and \(\partial_0^cc_1\) are frozen
after their independent original integrations. They are not reassigned
to the same transition used in another trace.

## 4. Midpoint fold and full adjunction

In the native frame, \(-C\gamma_0\) is real, symmetric, unitary and
anticommutes with \(\gamma_0\). The current has its positive adjunction;
the centered derivative and the complete heavy difference have its
negative adjunction. Multiplication by \(\gamma_0\) reverses that sign.
The two folded readers have the positive adjunction because their
scalar coefficient is even and their gamma-zero coefficient is odd
under ordered-pair reversal.

At the midpoint, full pair reversal, or equivalently conjugation and
trace cyclicity, makes equally signed adjunction pairings real. This
justifies equation (21), and makes the midpoint null a complex zero.
The original non-midpoint pairing need not be real.

The midpoint squared norm is exactly

\[
\frac{G_+^2+(\partial_0^cc_1)^2}{2}c_2(N/6)
+\frac{G_+^2-(\partial_0^cc_1)^2}{2}c_2(N/2)
+G_+(\partial_0^cc_1)c_1(N/6).
\]

The plus sign in the last term is correct. A possibly negative
coefficient of \(c_2(N/2)\) is not separately treated as a positive norm.
The full square is positive, and pairing it with the original current
gives \(W\), proving the lower bound \(W^2/c_2(N/2)>0\).

The explicit padded Hilbert–Schmidt expression has smallest surrounding
exponent \(N/12-2\ge1\). It therefore needs no inverse transfer. Odd
periods use positive functional calculus for auxiliary cuts only;
the physical Ward clock remains the original integer \(N/3\).

## 5. Complete residual Gram and exact sign threshold

The source in equation (6) remains the entire heavy difference

\[
(\partial_0^c+\tfrac34\gamma_0)\chi^E
-(\partial_0^c-\tfrac34\gamma_0)\chi^B.
\]

All source and microscopic density terms represented by it are retained.
The unchanged signed numerator equals minus \(3W/8\) plus one half of
the corresponding folded real pairing. I checked the factor using
\(\chi^E-\chi^B=2\chi^E-\chi\) and the exact derivative-null identity.

The complete Hermitian Gram consists of the folded reader,
\(\gamma_0\partial_0^c\chi\), and \(\gamma_0\) times this whole source.
Its first/second entry is the complex zero established above. Expanding
its determinant gives equation (24), with the **absolute square** of the
full derivative–residual mixed term. At the original clock this mixed
term can be nonreal. At the midpoint its reality follows from the
matching negative adjunctions, rather than an unsupported assumption.

Both derivative denominators are strictly positive. At the original
clock this also follows from \(G_+>0\) and the ordinary two-reader Gram.
The midpoint positivity is inherited from actual noncommutation.
Every other denominator in the relative criterion (25a) is positive
by the established \(c_2,W>0\).

The threshold \(9W^2/16\) is exact: its square root must be less than
\(3W/4\), which pays the original \(3W/8\) after the factor one half.
Combining the actual relative reader bound with this Gram inequality
gives (25a). **The physical residual inequality in (25a) remains
unproved.** Removing the former spin-slope prerequisite is a proved
improvement; it is not a proof of that remaining inequality.

## 6. Strict folded interval and finite-period variance budget

I independently accept equations (1)–(18) of the folded-polarization
theorem. For \(h\ge1,E>0\),

\[
h\sinh E>\tanh(hE),\qquad
e^{hE}>1+h\sinh E.
\]

The positive difference
\(1-(1+h\sinh E)e^{-hE}\), summed over the full original coefficients,
proves the strict centered interval. Actual noncommutation supplies a
nonzero positive-energy term. Zero-energy terms are exactly zero in
this difference and retain their undifferentiated current weight.
The implication with the non-strict midpoint premise is therefore valid.

The forward-minus-reverse identities have the stated polarization signs.
The exact minimum is twice the smaller complete parity-class mass minus
the full reverse thermal cost. A positive within-pair deficit is
unavailable in the complete physical parity basis.

The two-history variance identity retains its negative thermal term.
Its bound is

\[
0\le
G_+\sum_j\frac{a_j^2}{b_j}
       \frac{\sinh E_j}{\sinh(hE_j)}
\le\frac{G_+c_2(N/2)}h.
\]

Ratios are evaluated only for nonzero slope weight; exact zero-energy
entries are assigned their original zero contribution before introducing
a hyperbolic cotangent. The full second moment is bounded by
\(G_++c_2(N/2)/h\), and hence by the stated neighboring trace plus that
midpoint term. Thus arbitrarily small positive energies cause no
unjustified interchange of complete sums.

Neither strict \(W\), strict scalar slope nor a positive variance by
itself pays the full reverse/thermal cost. The theorem states the
remaining integrated comparison explicitly.

## 7. Native original-link calculation

The parity theorem itself is inherited. I read its complete immutable
proof at 9942eea8a4cdf52620a997b54ae41ccb4e47ddd1, blob
6d8373c070adf27d77abc49aa21d84881773df31. Its full Gaussian and source
argument needs \(m>-1\); the printed smaller mass cap is not used.
At the requested endpoint,
\(I/2\preceq B_m\preceq13I/2\) and \(\kappa=1/7\).
Outgoing left derivatives transform into minus incoming right
derivatives and conversely. All four clover leaves, coherent orders,
Gauss-space states and temporal seams are preserved.

I independently reconstructed the new background's fundamental links
and complete adjoint matrices from the original generators. The entire
six-dimensional zero-momentum block has the stated number matrix and
pairing singular values \(0,0,3/2,3/2,3/2,3/2\). A full unitary canonical
basis change leaves the two flat modes and every other mode in the
complete Gaussian. The resulting identity on their four-state Fock
factor rules out a uniform one-slice odd canonical gap; it is not a
zero-gap assertion for the gauge-integrated physical transfer.

The four original clover words give exactly

\[
\frac12\operatorname{tr}(U_1U_2U_1^{-1}U_2^{-1})=\frac78,\qquad
F_{12}=-\frac{3i}{8}\sigma_3=\frac34T_3,
\qquad F_{13}=F_{23}=0.
\]

The actual magnetic color contraction is orthogonal to both flat
coefficients. The whole balancing matrix preserves this statement.
The complete derivative coefficients on every unit vector of their
two-dimensional kernel have the stated squares \(3/8\) and \(1/8\).
Differentiating the full inverse coherent conjugation gives annihilator
and creator coefficient squares \(3/8\) and \(1/32\), with zero
anomalous anticommutator. Thus the full-CAR squared norm is \(13/32\);
the original summed incoming-plus derivative gives \(13/8\).
There is no missing volume factor in the uniform link variation.

The normalized density-row coupling does not identify that row with
the entire electric current. Further site, color and direction
contractions remain necessary. The proof correctly keeps this distinction.
The finite Hilbert–Schmidt number \(25285/128\) is not used as a
full-volume physical estimate.

## 8. Magnetic bound and concurrent compatibility

I independently checked the new midpoint magnetic estimate. Its exact
scalar factor is \(x^{N/2-2}(1-x^2)^2/4\), with maximum at
\(x^2=(N-4)/(N+4)\). Both complete contact endpoints contribute \(48+48\).
This yields

\[
\|\partial_0^c\chi^B\|_{N/2}^2
\le\frac{1536}{(N+4)^2}
\left(\frac{N-4}{N+4}\right)^{(N-4)/4}
\le\frac{1572864}{9765625}.
\]

It is an absolute original-source estimate. In the algebraic diagnostic
\(\partial_0^c\chi^B=0\), the exact numerator is zero and the complete
Gram forces the sufficient product to be at least its threshold.
An unsigned magnetic norm upper bound alone therefore cannot pay
the strict signed comparison. This diagnostic is not asserted for
the physical family.

I read the complete concurrent a71504f1
[signed electric–magnetic current-cut note](../signed_propagated_current/signed_electric_magnetic_current_cut.md).
Its bounded multiplication representative, equations (5) and (14),
extends continuously to every ordinary folded-reader Hilbert–Schmidt
column. At zero opposite shift the valid resulting even-form upper
bound is

\[
\frac{2^{30}N^3}{\log N}\,
\frac{W[W+(N/6)(\partial_0^cc_1)^2]}{c_2}.
\]

This extension does not require the bounded hyperbolic multiplier to
preserve a Haar-derivative domain. It concerns the bounded representative,
with both output families retained. The donor's gamma-zero first-order
coefficient (17) and both ordered intervening-transfer commutators (18)
survive. The even added form is not the odd residual in (25a).

The current packet and parent summaries correctly distinguish this
application from a completed physical residual bound. Other concurrent
inward-current and compact-reference scope conclusions are separately
reviewed by the coordinator and physical agent; no new premise from
those results is imported into the frozen proofs reviewed here.

## 9. Attribution and source integrity

The older c851d098 null-reader note already contains an ordinary-metric
alternative without requiring a positive Ward matrix. It leaves the
sign of a different signed derivative baseline open. The c10364a0
opposite-cut refit explicitly assumes positive Ward weight. The
concurrent a71504f1 ordinary-metric approach is also preserved. The
new claims here are the explicit adjunction folds, the actual relative
reader bound, the exact midpoint norm and the full residual criterion
with the already proved positive baseline \(W\). They do not invent
ordinary Cauchy–Schwarz or the complete parity symmetry.

All twenty scientific manifest entries pass complete byte-count,
SHA256 and Git-blob checks, representing fourteen immutable addresses
and fourteen distinct blobs. The exact addresses are in the
[review audit](folded_polarization_review_audit.json).
The canonical native frame and its previously published correction are
preserved throughout.

I read the pinned Calibration.lean source. Its marked/unmarked
same-run normalization discipline is retained. No QCD mass theorem,
background Pfaffian inverse, absolute-Pfaffian replacement or new
physical coupling normalization is imported.

## 10. Executed verification and exact accounting

I read all three complete new verifiers and independently executed:

| Program | Exact assertions | Independent replay |
|---|---:|---|
| verify_folded_polarization.py | 1,424 | /tmp/folded_polarization_independent_replay.json |
| verify_native_source_polarization.py | 157 | /tmp/native_source_polarization_independent_replay.json |
| verify_midpoint_folded_ward_bound.py | 2,988 | reviewer_midpoint_folded_ward_replay.json |

Every independent output is byte-identical to its frozen author receipt.
The audit records exact commands, exit status and hashes. The total is

\[
1424+157+2988=\boxed{4569}.
\]

This includes supporting Clifford/CAR and source-integrity assertions in
the three new programs. Repeated executions, developmental checks and
older or concurrent programs are excluded. It is not a count of new
theorems, gauge integrals or formal proof obligations.

The folded-polarization program retains 25 complete four-state/four-output
fixtures and 6,400 independent ordered histories. The native program
uses the whole six-mode, sixty-four-state Gaussian and both coherent
orders. The folded-reader program retains 27 complete four-state/four-output
fixtures and 6,912 independent Ward-history pairs. Its nonreal cross
terms explicitly test complex absolute squares; six indefinite-weight
examples satisfy each folding certificate. Those examples establish
the finite algebraic scope, not an interacting physical endpoint sign.

## 11. Full relevant acceptance audit

The immutable main496 ledger and assessment retain map 1.5.0 and
reviewed Wilson–Majorana value \(1012/25=40.48\).

| Existing supplier | Assessed status | Why this packet does not earn a new award |
|---|---|---|
| B08.3.3 | Open | The complete original negative numerator, with strict margins at every required cutoff on the same coupling family, remains unproved. The full residual comparison (25a) is still conditional. |
| B08.3.4 | Complete | The actual positive-side award is already present; a new negative-endpoint reader estimate does not create another positive-side award. |
| B08.3.5 | Open | No actual admissible masses, regular nearby residual witnesses with \(N\)-scaled physical mass tending to zero, or simultaneous prescribed coupling solution are constructed. A possible common numerator/denominator zero is not resolved by this reader estimate. |
| B08.3.6 | Complete | Its actual-current normalization and specified local-transport estimates are one already awarded supplier. The new relative reader bound receives no duplicate fraction of that award. |
| B08.4 | Open | No single compatible interacting tuned bare trajectory with the required additive control and physical mass limit is constructed. |
| B08.5 | Partial | The actual critical trajectory's complete locality/source domain and identification with the renormalized soft mass, including induced higher-fermion terms and physical units, remain unproved. |
| C14–C18 | Partial/open | The new finite-cutoff current bound does not establish physical-resolution massless-source integrability, a closed quantitative blocking step, a fixed-physical-data running recursion, arbitrary-depth analytic induction or normalized source ratios through that induction. |

The earlier B08.1, B08.2 and B08.3.1–B08.3.2 suppliers are already
complete. No existing unpaid supplier inspected here is closed by the
new reader theorem. No fractional credit is introduced for a stronger
conditional estimate.

In particular the next negative-side award still requires

\[
P_N(-1/2,4\log N)<0
\quad\text{for every }3\mid N,\ N\ge36,
\]

or a complete equivalent construction meeting the unchanged original
B08.3 clauses. The packet proves useful new inequalities but does not
establish that condition. The reviewed value therefore remains
\(40.48\); the contemplated \(40.52\) has not been earned.

No ledger, assessment, acceptance, ownership or physical-source
definition is changed by this review.
