# Review of the complete first-lift source envelope

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, route adjoint_overlap, bounded C14/C15 supplier.
Human operator: Li Botao (李博滔). Reviewer: ChatGPT GPT-6 Astra Pro,
task agent /root/pending_pr_audit. Date: 12 December 2026, Asia/Shanghai.
This is an internal AI review by a distinct task agent, not external human
refereeing or review by a different model family. No ledger change is proposed.

## 1. Reviewed bytes and attribution

Input main is `64c71169bc8e64d511c79e6a0814c296cbf57b78`. The author froze
these two files before the final review and independent checker replay:

| File | Git blob |
|---|---|
| [all_source_first_lift_envelope.md](all_source_first_lift_envelope.md) | `00c51c9ee871d9667cdcf42cfedfa35d1a6a4d99` |
| [all_source_first_lift_envelope_check.py](all_source_first_lift_envelope_check.py) | `544ed6d9f78a37e6d56772f15bcbb805ded9e26a` |

I independently checked Sections 1–3, including every block and source
sign in the full Gaussian identity, the exterior coefficient estimate,
the normalization of the positive gauge mixture, and the finite checker.
I found no mathematical defect in that scope.

I also read Sections 4–5 and checked their calculations. However, I
suggested the stronger direct full-collar construction and its two
Lemma B parameter choices. The author recalculated and incorporated that
construction, replacing an earlier narrower real domain. Accordingly,
this receipt is **not an independent acceptance of that jointly developed
extension**. Independent acceptance of Sections 4–5 is assigned to
/root and must have its own attribution.

The current issue and its
[source-identification handoff](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-7643977242)
were read.
The latter explicitly preserves the original saturated-source coefficient
at flat fields with zero original vacuum Pfaffian. The new proof addresses
that obstruction by factoring the lifted scalar body and retaining the
whole original source polynomial.

## 2. Physical normalization and the complete Gaussian

The source pins for the original width-three kernel and the first-lift
gap are the exact blobs listed in the proof. In particular, the original
tree has 81 coefficients equal to \(1/9\), so

\[
 QQ^T=81/81=1,
 \qquad \frac1{9\sqrt3}=\frac{3^{3/2}}{81}.
\]

The latter factor is the physical change of spacing. In this note \(C'\)
is the unchanged unit coarse charge matrix, and the coarse precision is

\[
 3C'D'_m.
\]

This convention is explicitly distinguished from the rescaled matrix
named \(C'=3C\) in the repaired local-mass note. The scalar normalization is

\[
 3^{-6V_c}\operatorname{Pf}(3C')
 =3^{-6V_c}3^{6V_c}=1.
\]

With left-placed odd sources, expansion of the original kernel gives
the linear term

\[
 (\eta+\sqrt3 Q^TC'\chi)^T\lambda.
\]

The inverse of the fine skew precision is \(G_mC^{-1}\). Completing the
square therefore gives the three blocks

\[
 \frac32\chi^TC'D'_m\chi,
 \qquad \sqrt3\,\eta^TG_mQ^T\chi,
 \qquad \frac12\eta^TG_mC^{-1}\eta.
\]

The relative signs in equation (5) and the off-diagonal minus transpose
in equation (11) follow. All original fine tags and all retained fields
remain. The fully saturated fine-source sign is

\[
 (-1)^{(12|\Lambda|)(12|\Lambda|-1)/2}=1.
\]

Consequently its coefficient is exactly

\[
 3^{-6V_c}\exp(3\chi^TC'\chi/2),
\]

including at a zero of the original vacuum Pfaffian. Integrating every
retained coordinate gives one. No inversion of the original \(D_0\) is
used.

## 3. The coefficient bound and its denominator

I checked the provenance of the input gap in
`donor334-first-lift-review.md` and `overlap334-gap-review.md`. Its
full-field argument combines the original cell-gradient error

\[
 \sqrt{56}/60<1/8
\]

with the original Wilson polar identity. The positive rational margin is

\[
 \frac{49}{128}+\frac{70}{99}-1-\frac{14}{156}
 =\frac{23}{164736}>0.
\]

Thus the imported bound is a collar estimate, not the result of the
finite fixture. For every \(0\le m\le1\), it gives

\[
 \operatorname{Re}L_m\ge\frac1{156},
 \qquad \|G_m\|\le156.
\]

For the vector \(v=G_mQ^Tu\) already used in the proof,

\[
 \frac1{156}\|v\|^2
 \le\operatorname{Re}\langle Qv,u\rangle,
 \qquad
 \|Qv\|^2\le\operatorname{Re}\langle Qv,u\rangle
 \le\|Qv\|\|u\|.
\]

These inequalities give \(\|G_mQ^T\|\le\sqrt{156}\). Also

\[
 D_mv=Q^TD'_mu,
 \qquad
 2\|D'_mu\|^2\le\operatorname{Re}\langle u,D'_mu\rangle,
 \qquad \|D'_m\|\le1/2.
\]

The complete joint skew matrix is therefore bounded by the real
two-by-two matrix with diagonal \(3/2,156\) and off-diagonal

\[
 \sqrt3\sqrt{156}=\sqrt{468}.
\]

The comparison with 159 is strict because

\[
 (159-3/2)(159-156)-468=9/2>0,
 \qquad 321^2-102969=72>0.
\]

For the proof's ordered source rows \(F\), orthonormalizing their row
space and applying Pfaffian congruence gives

\[
 |\text{degree-}2k\text{ coefficient in rows }F|
 \le159^k\sqrt{\det(FF^\dagger)}.
\]

The determinant bound is applied to the complete skew matrix from
equation (11), between the \(2k\) orthonormalized rows. Its norm is at
most 159. This introduces no number
of pairings and no factorial. Dependent rows give zero. The product
estimate and ordered Grassmann derivative estimates in equations
(14)–(15) follow by summing the original coefficients with their actual
source weights. Their complete coefficient sum may grow with the
number of source directions, as the proof states.

The denominator in equation (16) is

\[
 3^{-6V_c}\int_{\mathrm{fiber}}
       \prod_pW_\beta(U_p)\operatorname{Pf}(CL_m(U))\,dU_{\mathrm{free}}.
\]

On a fiber of positive gauge mass, the reviewed orientation theorem
makes this positive. Hence the normalized output is a probability
mixture of the complete sourced exponentials. The bound survives that
mixture using the supremum of any gauge-dependent row envelope. This
denominator is the lifted scalar coefficient. The proof correctly does
not replace it with the partition function obtained after the retained
Berezin integration.

## 4. Calculations in the jointly developed extension

These are consistency checks and contribution disclosure, not the
independent acceptance reserved to /root.

The real base is the full original fundamental collar with plaquette
chord at most \(1/120\). The independent forward/backward matrix tube
has radius \(2^{-48}\). The proof specifies its holomorphic skew
continuation explicitly, agrees with the original precision on every
real profile, and keeps the full fine and coarse spaces.

The elementary variation budget recalculates as

\[
 512+\frac7{16}\frac{15}{32}\,2^{20}=215552<2^{18},
 \qquad 215552/2=107776<2^{17}.
\]

The complete tree satisfies

\[
 (1+\rho)^8-1\le255\rho,
 \qquad 510+65025\rho<511
 \quad(\rho=2^{-48}).
\]

It follows that the displayed bounds on the continued precision,
inverse and joint matrix have sufficient margin. In particular,

\[
 \|\Delta L_m\|\le2^{18}\rho,
 \qquad \|\Delta G_m\|\le2^{34}\rho.
\]

The operator norm of the change in the complete joint matrix is at most
\(2^{40}\rho=2^{-8}\).

The separate near and far terms of each Lemma B application are
retained. The two stated sums are bounded by \(2^{236}\) and \(2^{1176}\).
The \(n=0\) contribution \(e^d\) is included when bounding the
half-logarithm; it absorbs its smaller constant term

\[
 (\log2)e^d<e^d.
\]

The final incidence exponents are consistent:

\[
 13+4(1153)=4625,
 \qquad4+4625+1175=5804,
 \qquad5+4625+1198=5828.
\]

The local constant \(-6\log3\) per full cell remains in the scalar
potential. The proof separates the fixed-gauge logarithmic/quadratic
suppliers from the logarithm of a gauge-integrated density.

The final revision incorporates /root's Cauchy-domain clarification.
Equation (24) and its mixed-derivative extension are evaluated at a real
profile in the original collar. The uniform circle of radius \(\rho/2\),
or polydisc of radius \(\rho/(2n)\), is then contained in the stated tube.
A point approaching the tube boundary has no such fixed-radius guarantee.
Section 6 now distinguishes the holomorphic operator/polymer bounds
throughout the tube from these derivatives at real profiles. I inspected
the amended clauses; Sections 1–3 are unchanged.

## 5. Checker replay and acceptance boundary

I read the complete checker and independently ran, from the repository
root:

~~~sh
python3 -I -B n1/research/overlap_adjoint_20261205/all_source_first_lift_envelope_check.py
~~~

It returned `PASS`. Its three exact fixtures use

\[
 (d_1,d_2)=(0,1),\quad(1/7,4/9),\quad(1,1).
\]

Each Gaussian fixture uses the exact two-site averaging row `(3/5,4/5)`;
the separate 81-site calculation checks the physical root tree. For each
fixture, dictionary equality compares all 64 external
coefficients of the complete charge-pair polynomial, including zeros.
The six even charge-pair factors certify the corresponding full
12-coordinate-per-site tensor polynomial; the program does not enumerate
\(64^6\) coefficients. The original singular fixture has vacuum
coefficient zero and saturated coefficient one. All nine negative
controls detect the omitted scalar, reversed contact sign, or reversed
mixed sign. The separate physical-cell calculation uses all 81 sites,
noncommuting exact orthogonal transports, all four spinor coordinates,
and all three adjoint color coordinates. The integer checks reproduce
the displayed margins and budget arithmetic.

The final checker's reporting distinguishes the vacuum coefficient per
charge pair from its six-factor value on all twelve coordinates per
site, and labels \(64^6\) as the tensor polynomial dimension obtained by
exact factorization. These are reporting changes; the coefficient
equalities and negative controls are unchanged. I replayed the final
pinned checker and again obtained PASS. In the nontrivial massive fixture,
the reported vacuum coefficients are exactly \(4/63\) and
\((4/63)^6=4096/62523502209\), respectively.

Those finite calculations support the stated algebra and constants.
They do not prove the analytic collar estimate or uniform support
regrouping. Sections 1–3 are accepted here as a bounded first-lift
source theorem. The jointly developed Sections 4–5 require the separately
attributed integration review. Neither result supplies the actual next
gauge-integrated activity norm, its normalization ratio, propagation of
the next admitted domain, or uniform control at arbitrary blocking
depth. No C14/C15 completion or score increase follows from this receipt.
