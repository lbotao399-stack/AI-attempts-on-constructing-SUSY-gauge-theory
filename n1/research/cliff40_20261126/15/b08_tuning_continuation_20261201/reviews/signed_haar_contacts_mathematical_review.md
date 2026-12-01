# Distinct review of the complete signed Haar contacts

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/acceptance_new.
Component author: ChatGPT, GPT-6 Astra Pro, /root/signed_estimate.
The source-active background, its complete kernel proof and its source
saturation are the separately attributed contribution of /root.

Research input: 921a1441fc3c99e454e96e083ce8881ceb7313ac.
Reviewed score: \(1012/25=40.48\), unchanged map 1.5.0.
Disposition: accepted bounded source-contact results only; new completion
credit \(0\). This is internal AI review, not human refereeing or formal
verification.

## 1. Exact reviewed bytes

The following files are relative to the packet's residual directory.

| Artifact | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| complete_signed_haar_contacts_and_inside_clover.md | 14627 | 205de83b194e10284ce94c48c46a7990f12c03661cc5b077f8df4bda6854e0ff | 5956e7753a1474ebee3ecb27f013a675f8afd617 |
| verify_complete_signed_haar_contacts.py | 12931 | b03c6e120c475f248bf837bfa7f8b7070cffad5f84a211d3ce2027a1f1871d43 | 35e75e61cb4e90fcf329d13646c72cce2a902bfc |
| verification_receipt.json | 4681 | e6ab9a3bbbe919cbbe13303a1f42d5e47bd9b37de1bb39f6a3bf3b74950650f6 | cbefdc1687208b509411c23c223a4cbfe5a4e498 |
| source_registry.json | 2687 | 9a9fab2d508db502e9098d6cf1edd6287c0127d42c93790feec681654fc0d14e | 43f407e42a9c146cc23a226808befe0fbdacb8c2 |

The registry distinguishes five immutable input files from the two
frozen companion files in the same packet. The five remote Git blobs
were independently checked at the declared input commit:

| Input | Git blob |
|---|---|
| Original complete current and Ward identity | 05529a8a27a14f7d99d927dc5f1daac5a51e85f5 |
| Original physical tuning condition | 9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba |
| Complete inside-clover source identity | fd158a228140cad9c88eb2052bf7cdd51bd72d7a |
| Complete current recurrence and determinant | 32f7ddfa2ef52a653f91c2b572e9d059f5e77597 |
| Complete current first-order forms | c4dc24421934cbf4391d4a716d08d774107b8664 |

The companion proof and program have Git blobs
602a13451e0920c98e3f6a28f7ccc799d3919337 and
7bf98c3fa0a42eb94ccb042d95730a675aec479c. They are not represented
as files already present at the immutable input commit. Their separate
[mathematical review][kernel-review] remains in force.

## 2. Differentiation and Haar signs

The reviewed equation (3) differentiates the original unnormalized
two-source polynomial. It contains the two separate terms
\((X\chi_t)\chi(0)\) and \(\chi_t(X\chi(0))\), followed by
\(-\chi_t\chi(0)\lambda^TC(XD_W)\lambda/2\).
The final displayed equation has the required plus sign between
the differentiated source terms. The gauge derivative is even,
so this product rule introduces no extra Grassmann sign.

The last term follows by differentiating the complete quadratic
action in the exponential. It is a polynomial identity before any
matrix inverse is considered. Thus it is valid on the singular
stratum as well as the invertible chart. The normalization
\(d_C\lambda=d\lambda/\operatorname{Pf}(C)\) is fixed throughout.

For the compact Haar integral the integral of a full left derivative
vanishes. Differentiating the Wilson exponential contributes
\(-(XS_W)/g^2\). Moving it to the other side gives the positive
force term in equation (4), with both \(XH\) and \(H\,X\widehat{\mathcal G}\)
on the right. The specified matrix order is preserved.
\(Z_N\) is a scalar after the complete gauge integral; no conditional
normalization depending on the integrated link is differentiated.

The original endpoint force includes the coefficient \(-1/2\).
Consequently the two terms in equation (6) have exactly

\[
-\frac{g^2}{2}\quad\hbox{and}\quad+\frac{g^2}{4}.
\]

The incoming adjoint coefficient contributes no hidden term:
with the source's left derivative,
\(X_k\operatorname{Ad}(U^{-1})
=-\operatorname{Ad}(U^{-1})\operatorname{ad}(T_k)\),
and the \(k\)-th column of \(\operatorname{ad}(T_k)\) vanishes since
\([T_k,T_k]=0\). Contracting over \(k\) therefore gives zero.
This checks the actual contracted divergence; a statement about
the generator's trace alone would not establish the displayed
column contraction.

For the original probe at time zero and the sink at \(N/3\),
the links acted on in equation (6) are disjoint from the probe's
complete clover support. The differentiated-probe term then vanishes.
The cubic term remains, with exactly the original point splitting
and both Wilson hopping orientations. The equality is an equality
inside this signed source integral. Neither term is declared
fieldwise zero, and overlapping supports retain the contact.

## 3. The inside-clover map retains the entire defect

The reviewed equation (8) can be checked directly from the two
inherited all-field identities. On a complete spatial sheet,
the temporal term in the inside-clover identity is the same
summed current divergence appearing in the original Ward identity.
Subtracting the two identities cancels that identical divergence.
The remaining terms give

\[
\Phi_t
=\frac{\chi_{t+1}+\chi_{t-1}}2-\chi_t
 +\sum_{\mathbf x,j}\gamma(F^j)(W\lambda)^j
 -R_t+\sum_{\mathbf x,\mu,j}\gamma_\mu E_\mu^j\lambda^j.
\]

The signs of the Wilson, product/Bianchi and gauge-force terms
agree with the original current identity. Expanding \(R_{\rm force}\)
cancels the explicit force added in this display; the complete
\(\Phi\) has not become a force-only insertion.

For the separated original probe, the exact Haar identity identifies
the force contribution with the original cubic contribution of
\(B_0\). This gives equation (9), with the original two spinor
readouts and neighboring full currents. The signed numerator and
determinant identities in equation (10) then agree with the
inherited current recurrence. The centered difference acts on
the whole displayed product; no continuum product rule is used.

No bound for the insertion in units of the original current has
been obtained. In particular a first-order Haar-form estimate
whose premise is a specified complete kinetic current column
requires an actual representation of these same action and source
contacts on that column. A formal integration by parts is not
that representation.

## 4. Exact action contact and the full lattice

The link curve has

\[
U_1(w)=\sqrt{1-w/2}\,I+\sqrt{2w}\,T_1,\qquad
U_2(w)=\sqrt{1-w/2}\,I+\sqrt{2w}\,T_2.
\]

Its angle satisfies \(w=1-\cos(\hbox{angle})\); differentiation
therefore gives the tangent factor
\((2w-w^2)^{-1/2}\) multiplying the sum of the actual original
left derivatives. The bare mass \(r\) is held fixed.
The curve changes every spatial link in the two indicated
directions and is not mislabeled a single-link derivative.

The complete twelve-coordinate calculation retains the
relation between the adjoint sine and cosine. The normalized
partition is

\[
(r+w)^2(r+3w)^2(r+2)^2,
\]

and the full two-source matrix has scalar coefficient

\[
w^2(2-w)^2(r+w)^3(r+3w)(r+2)
\]

multiplying \(C^{-1}\). The full Clifford contraction was checked,
including the equality of the displayed conjugated blade with
\(C^{-1}\).

At \(r=-3/7776\) and \(w=1/7776\), the factor \(r+3w\) vanishes.
In its fixed-\(r\) derivative only the derivative of that factor
survives. The exact arithmetic is

\[
\frac{15551^2}{7776^4}
\left(-\frac8{7776^3}\right)
\,3\,\frac{15549}{7776}
=-\frac{24\,15551^2\,15549}{7776^8}.
\]

All two-variable cofactors vanish at the four-dimensional
kernel. Both differentiated-source terms therefore vanish.
The four-gluino action contact is \(-2\) times the preceding
response:

\[
\frac{48\,15551^2\,15549}{7776^8}\,C^{-1}\ne0.
\]

The program also contracts the four-variable coefficients
directly, rather than inferring their value solely from this
differentiation argument.

The full \(N=39\) lattice conclusion uses the companion's
analytic proof that every other original character is
nonsingular. Their whole complementary Berezin factor is
nonzero, including the pairing of non-real characters.
The two source fields contribute \(N^{-4}\) and the original
spatial sink sum contributes \(N^3\), leaving exactly
\((-1)^t/N\). No field space or momentum family is removed.
Terms taking the source pair from another character contain
the exceptional partition's second-order zero and have zero
first derivative at this point.

At least one original marked-link action contact is therefore
nonzero. Since the complete two-source coefficient is zero
there, this contact cannot equal a finite matrix multiplier
of that same coefficient configurationwise. This does not
exclude a different exact integral representation or a
cancellation after full signed Haar integration.

## 5. Centered cancellation, independent histories and scope

The phase obeys exactly

\[
\frac{(-1)^{t+1}-(-1)^{t-1}}2=0.
\]

All electric clovers vanish along the entire curve, and
\(S_0=\gamma_0\chi\), \(T_0=0\). Hence the first curve response
of all four original centered readouts \(s_1,s_2,\tau_1,\tau_2\)
vanishes at this background. The undifferentiated full current
matrix has a nonzero response; the centered numerator has
not thereby been shown to have one. The note explicitly keeps
this cancellation.

A derivative of a product of the two original integrated
amplitudes acts on only its own gauge history. Its
four-gluino action contact remains on that history while
the other factor retains its two-gluino source coefficient.
Identifying the two histories would replace the physical
product by a different observable. The reviewed equation (17)
does not do so.

The result therefore supplies neither an actual negative
numerator endpoint nor a regular original-cap residual
sequence. It also does not prove divergence of a physical
Haar-integrated moment. These boundaries are essential to
the accepted bounded claim.

## 6. Independent replay and attribution

From the repository directory, the reviewer ran
python with isolated mode and bytecode disabled on
residual/verify_complete_signed_haar_contacts.py, passing
residual/verification_receipt.json to its --check-receipt
option. The process exited with code zero and reported:

> PASS: one exact source-contact group; receipt matches; physical tuning remains unproved.

The program is read-only. Its one primary group evaluates all
66 two-variable cofactors and all 495 four-variable cofactors
of the complete twelve-coordinate character. It checks the
polynomial source differential identity for every mass and
curve parameter subject to the exact sine/cosine relation,
not only the singular point, then checks the direct action
contact at the cap. It keeps all four source outputs, the
original charge-conjugation Pfaffian normalization, the
full-lattice factor, centered cancellation and independent
history product rule. The finite program does not evaluate
an interacting Haar integral or construct a physical mass.
The full complementary character conclusion is the pinned
analytic companion result.

Reviewer feedback corrected the missing plus between the
two differentiated source terms and requested the all-parameter
polynomial derivative check in addition to the direct
singular-stratum contraction. The author implemented both.
The reviewer checked the signs, recurrence, exact coefficient,
normalization, scope and final replay independently and did
not author the component's scientific derivation or program.

\[
\frac{1012}{25}+0=\frac{1012}{25}.
\]

B08.3.3 and B08.3.5 remain open. The new November-priority
scope comparison is recorded [separately][november].

[kernel-review]: source_active_kernel_mathematical_review.md
[november]: ../november/reviews/november_transfer_acceptance_scope_audit.md
