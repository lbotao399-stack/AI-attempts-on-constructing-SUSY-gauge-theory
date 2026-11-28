# Independent analytic review of the complete thermal sign obstruction

Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, agent /root/tuning_rg.
Date: 27 November 2026, America/Los_Angeles.
Exact input: 47c86c54fef029f2fd68d024d02c39a605bd7459.

**Verdict: accepted within its explicit auxiliary scope; no blocking issue.**
I did not author the six-mode construction, its selected electric weights,
the new proof note, or its checker. I read the complete note and checker,
the inherited complete-trace routines, and the pinned original action and
defect formulas. I replayed the checker without its write option. The
replay equals the supplied certificate exactly. This is an internal AI
review, not external peer review.

## 1. Original positive bare-mass statement

The pinned original matrix has
\[
\frac{D_W(m)+D_W(m)^\dagger}{2}
=mI+4I-\frac12\sum_{\mu=0}^3(T_\mu+T_\mu^\dagger)
=mI+\frac12\sum_{\mu=0}^3(T_\mu-I)^\dagger(T_\mu-I).
\]
Unitarity includes the original antiperiodic temporal seam. Thus
\[
m\|\lambda\|^2
\le\operatorname{Re}\langle\lambda,D_W(m)\lambda\rangle
\le\|\lambda\|\|D_W(m)\lambda\|.
\]
For \(m>0\), the full finite matrix is injective and invertible,
and \(\|D_W(m)^{-1}\|\le1/m\). At \(m=1/2592\) the bound
is exactly \(2592\). This does not order the two separately
integrated products in the Ward numerator.

The pinned original defect retains the lattice remainder, Wilson
insertion, and point-split cubic gluino term. Its Wilson contribution
contains \(\gamma(F^a)(W\lambda)^a\), not the positive quadratic
form of the Wilson operator. The distinction made in section 1 of the
reviewed note is necessary and correct.

## 2. Complete auxiliary trace and centered differences

The checker independently constructs all six canonical annihilation
operators on all 64 occupation states, with their fermionic signs.
The four coherent Majorana rows include both creation rows and their
charge-conjugation signs. The complete transfer eigenvalues are
\(2^{-n_1-\cdots-n_4}3^{-n_5-n_6}\), so summing every state gives
\[
Z_N=(1+2^{-N})^4(1+3^{-N})^2.
\]
The outer factors in each marked source and the padding by two in
the inherited thermal trace agree exactly. Both thermal orientations
occur. The readout formulas in equation (9) follow by summing each
mode's two orientations and all other modes' occupations.

For the existing folded coefficients,
\[
c_1=-b_1\sinh(h\log2)-b_2\sinh(h\log3),\qquad
c_2=b_1\cosh(h\log2)+b_2\cosh(h\log3).
\]
Centered time differentiation contributes \(\sinh(\log2)=3/4\)
and \(\sinh(\log3)=4/3\), with their product exactly one.
The cross-frequency expansion gives
\[
c_1\partial_0^cc_1-c_2\partial_0^cc_2
=\left(\frac43-\frac34\right)
b_1b_2\sinh[h\log(3/2)]
=\frac7{12}b_1b_2\sinh[h\log(3/2)]>0.
\]
The proof applies to every stated \(N\), including odd multiples of
three. Half-integer folded powers at odd \(N\) cause no change to
the exact integer-power trace formulas.

## 3. Numerator, denominator, and mixing

For both sign choices, the signed perturbations cancel in the mixed
determinant because
\[
\frac{4/3}{6912}=\frac{3/4}{3888}=\frac1{5184}.
\]
Consequently
\[
\delta
=\frac7{24}b_1b_2\sinh[h\log(3/2)]
=\frac12(c_1\partial_0^cc_1-c_2\partial_0^cc_2)>0.
\]
The complete current identities
\[
s_1=\partial_0^cc_2-2\tau_1,\qquad
s_2=\partial_0^cc_1-2\tau_2
\]
give the numerator in equation (14). Its coefficient is exactly
\[
\frac1{3888}-\frac1{6912}=\frac7{62208}.
\]
Therefore
\[
\mathfrak m
=\mathbin{\pm}\frac{7/62208}{7/24}
=\mathbin{\pm}\frac1{2592},
\qquad
A=2-
\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{\delta}
=0.
\]
The normalized and raw numerators differ by the same positive
\(Z_N^2\), so their signs agree.

## 4. Strict electric/magnetic Gram and the defect

All electric and magnetic coefficients lie strictly between zero and
one. Expanding both diagonal pairings and their mutual pairing makes
the same-frequency Gram terms cancel. The remaining expression is
\[
\det\operatorname{Gram}_t(\chi^E,\chi^B)
=b_1b_2\cosh(h\log2)\cosh(h\log3)
\left(\frac7{62208}\right)^2>0.
\]
Each mutual term is also strictly positive. Thus strict Gram
positivity does hold in both families; it is not merely inferred
from the full-current norm.

At the assigned auxiliary bare mass \(m=1/2592\), zero mixing gives
\[
s_i=-\mathfrak m c_i,\qquad
b_i=(\mathfrak m-m)c_i
\in\left\{0,-\frac2{2592}c_i\right\}.
\]
Hence \(c_1b_2-c_2b_1=0\) in both families. The note correctly
states that this defined auxiliary defect is not the original
Wilson cubic defect polynomial. Its full marked columns are not
claimed to be clover currents of an actual Wilson gauge field.
The example therefore excludes an inference from the stated
thermal and linear-algebraic premises alone. It does not establish
a negative physical Ward mass at positive Wilson bare mass.

## 5. Replay, attribution, and acceptance boundary

The read-only exact replay tests both signs at \(N=36,39\), using
all 64 states and four spinor rows. It passed the eight declared
grouped exact checks. The 24 inherited trace assertions are inside
that coverage and are not added to the count. Three source pins
were verified separately, including their Git blobs, SHA-256
digests, and byte counts. The saved replay equals the author
certificate; no certificate was regenerated by this review.

The companion snapshot freezes the reviewed scientific files,
the author's receipt, the three inputs, this review, and the replay.
No additional mathematical check count is assigned to the review.
No compact Wilson integral was evaluated. No actual endpoint
sign, tuned sequence, or new milestone credit is proved.
