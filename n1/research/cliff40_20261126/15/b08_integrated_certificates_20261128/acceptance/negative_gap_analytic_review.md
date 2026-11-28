# Independent analytic review: complete negative-endpoint Wilson gap

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/acceptance_audit`. Author: `/root/ward_mass`.
Task: Issue 149, `cliff40-15`, original Wilson–Majorana route.
Input repository commit: `e06af0b4708af246e463acf8083d2d8bc79492e5`.
This is an internal AI analytic review, not external human refereeing
or verification by a formal proof assistant.

Reviewed proof: `../ward_mass/negative_mass_complete_gap.md`.
Frozen proof SHA-256:
`a437947e4c06451152bbdaa00d758ececfaeead922169ce73ac31e1121a0d9e4`.

**Decision: accepted at its stated complete-field, small-plaquette scope.**
The proof establishes the full negative-endpoint inverse, the entire
cubic Ward-defect readout, and all their conditional bare-mass derivatives
on that event. It does not establish either
integrated sign or any new B08.3 completion credit.

## 1. Exact operator algebra

I independently expanded the literal anticommutator identity (9).
Writing out its first two positive terms gives twice the second
direction's Hermitian term, minus its two mixed products with the first
direction's Hermitian half-sum; the two unitary conjugations cancel
exactly. No commutativity between shifts was used.

The remainder is the average of two differences between a Hermitian
operator and its unitary conjugate. Each difference has norm bounded
by the mixed-shift commutator bound. Thus (10) has coefficient one
times that adjoint commutator bound, rather than an omitted factor two.

I also independently expanded the full square in (11). The same-direction
identity (12) cancels the diagonal Wilson squares and linear terms.
The surviving error families have exactly

\[
6+6+12=24
\]

terms. The two-shift commutator families are Hermitian after their stated
Clifford factors, so their operator-norm estimates give the required
lower quadratic-form bounds. The fundamental-to-adjoint estimate

\[
\|\operatorname{Ad}(U_p)-I\|\le2\|U_p-I\|
\]

follows in the complete color Hilbert–Schmidt norm directly from
\(UXU^{-1}-X=(U-I)XU^{-1}+X(U^{-1}-I)\).
This proves the stated total coefficient \(24\cdot2=48\).

Every elementary loop crossing a boundary has the same canceling scalar
spin signs. Translations, inversion and conjugation of a fundamental
plaquette preserve its operator norm. No global gauge fixing, commuting
holonomy, restricted source, or discarded momentum sector enters.

The exact square identity was independently checked by
`verify_negative_gap_algebra_independently.py`, using a noncommutative
word algebra with only adjacent unitary cancellations and the complete
four-generator Clifford relations. Its full square has 201 nonzero
word coefficients. All six anticommutator identities and the full
Wilson-square identity agree exactly. This algebra checker is not
a physical gauge integral or a formal proof-assistant certificate.

## 2. Endpoint and the complete inverse

For \(-1\le m<0\), the reverse triangle inequality and
\(\sqrt{1-x}\ge1-x\) on \([0,1]\) give precisely

\[
\sigma_{\min}(D_W(m))\ge
|m|-48\max_p\|I-U_p\|.
\]

At the stated endpoint and threshold,

\[
\frac1{2592}-\frac{48}{311040}
=\frac1{4320}>0.
\]

The matrix is finite and square, so this lower singular bound proves
invertibility and the norm bound 4320 on the entire original space.
No normality assumption is needed. The proof's sharper square-root
bound is also correct on its explicitly positive domain.

The whole interval \([-1,-1/2592]\) has this same lower bound under
the same plaquette assumption. Only its intersection with the original
mass cap is relevant to the present endpoint application; using the
larger interval does not enlarge the physical tuning domain.

## 3. Thermal distance and all mass derivatives

Under the stated scalar temporal weight the changes in the forward and
backward hop coefficients have modulus at most \(e^h-1\). The product
\((I-\gamma_0)(I+\gamma_0)=0\) makes the cross terms vanish when the
complete changed-hop matrix is squared. The sum of the two remaining
spin factors is the identity with the original one-half hopping
normalization. Thus the norm of the perturbation is at most \(e^h-1\),
with no extra factor two and with every spinor entry retained.

The allowed range \(0<h<\log(4321/4320)\) therefore gives (13).
For the exact choice (14), the inverse denominator is \(t+4320\).
The exponential comparison uses

\[
\frac{t}{(4321/4320)(t+4320)-1}<1,
\]

so the displayed factor e is valid for every positive t, including
the finite regime t\le4320. Circular temporal distance retains the
backward thermal image and the seam; no open-line replacement occurs.

The derivative identity (16) follows from the scalar mass perturbation
of the full inverse. Conjugating the whole power by the same fixed
weight gives (17) with the exact factorial and denominator power.
The weight is not differentiated. Its source-row extension correctly
uses the minimum circular distance before optimizing a common weight.

## 4. Complete cubic insertion and its mass derivatives

The added equations (18)–(19) use the whole original breaking insertion.
The four linear row bounds sum to \(192+24+72+96=384\), giving
\(4\cdot12\cdot384=18432\) with the probe row and full spin trace.
The cubic coefficient retains all twelve direction/color terms,
all three Wick pairings, the original factor \(g^2/4\), and both
link derivatives with total nuclear norm at most sixteen. Its factor
before the short inverse is exactly

\[
\tfrac14\cdot12\cdot3\cdot4\cdot12\cdot16=6912.
\]

Multiplication by the full short-inverse norm gives
\(6912\cdot4320=29859840\). Each odd–odd pairing has a complete inverse
joining the separated clusters, so the same temporal envelope at
minimum distance t−1 applies without deleting a pairing.

For r mass derivatives, the original linear rows and cubic coefficients
have no mass derivative. On the product of the two inverses the
Leibniz coefficient satisfies \(\binom rj j!(r-j)!=r!\).
There are exactly r+1 terms. Since \(4320\le t-1+4320\), their sum is
bounded by the stated \((r+1)!\) times the r-th power of the common
temporal factor. The single-inverse linear terms obey the same enlarged
bound. These are derivatives of the full conditional Wick expression;
additional gauge-density and signed-normalization derivatives would be
needed for a gauge-integrated response and are not asserted here.

## 5. Scope and score

The low-curvature condition is an estimate on a subset of the full
gauge integral. The proof does not replace the physical gauge law by
that subset. An invertible negative-mass Wilson matrix does not select
the Pfaffian sign, and a positive singular gap does not convert a
signed physical density into a probability measure.

The fixed threshold cannot be used for an unknown critical sequence
with \(|m_N|\to0\). Such an application would require a correspondingly
shrinking threshold and an independently proved original-law estimate
on its complement. The inherited all-plaquette probability estimate
does not silently acquire that new threshold's uniformity.

Neither original integrated numerator orientation is supplied. The
actual mass/readout and physical \(N\mathfrak m_N\) conditions remain
the unchanged B08.3 obligations. This theorem alone therefore adds
zero completion credit to the reviewed score 40.42.

## 6. Verification receipt

The author's exact checker was independently replayed on the frozen
files; the final result and hashes are in the adjacent
`negative_gap_review_receipt.json`. The author's complete period-three
fixture retains all 972 coordinates and noncommuting rational SU(2)
links. Its small two-dimensional mass-derivative fixture is separately
auxiliary; it is not described as the full Wilson integral.

The independent word-algebra check was also run successfully. Its
identity count and the author's internal assertions are not added to
the primary science count as new physical tests. No full N=36 physical
gauge integration or original tuned mass was computed in this review.
