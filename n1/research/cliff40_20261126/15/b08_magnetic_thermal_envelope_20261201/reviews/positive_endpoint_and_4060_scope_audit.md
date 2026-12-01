# Independent audit of the positive endpoint and the remaining 40.60 obligations

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Independent internal AI reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/scope_audit`. Task `cliff40-15`, Issue 149, Wilson–Majorana.
Scientific input: `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`, PR 239.
This note adds no completion credit and changes no criterion.

## 1. Frozen requirements and exact arithmetic

The inspected map is 1.5.0. Its input ledger has Git blob
`907edb7ca9bf348b5ca547bb87503470527a657d`. The relevant complete
clauses are those of B08.3.3, B08.3.4, B08.3.5 and their retained parent.

| Atom | Weight | Mathematical requirement |
|---|---:|---|
| B08.3.3 | 1/25 | Strict negative original numerator at the declared lower side, on the same actual coupling and paired interval at every required cutoff |
| B08.3.4 | 1/25 | Strict positive original numerator at the paired upper side, with strict margins on that same family |
| B08.3.5 | 2/25 | Actual admissible original critical masses, or regular controlled residual witnesses with the full physical limiting quantifiers |

The existing positive-endpoint review accepts only B08.3.4. Root reports
its separate scoring publication as PR 262, commit
`6628e24b45b30b59b79c3093d7aa6bb2efc15138`; that remote publication was
not independently fetched in this bounded mathematical audit.

The exact arithmetic is

\[
\frac{1011}{25}+\frac1{25}=\frac{1012}{25}=40.48,
\qquad
\frac{1012}{25}+\frac1{25}+\frac2{25}
=\frac{1015}{25}=40.60.
\]

Thus the two remaining original atoms must both be completed to reach
40.60 through this B08.3 route. A conditional root search or a theorem
on an empty possible-zero set earns neither atom. A complete alternative
proof of the unchanged parent can discharge all its children, as the
frozen criteria already allow.

## 2. Mass-domain interpretation

The frozen positive-side atom explicitly shares the declared search
data, not the unproved negative sign, with B08.3.3. Neither sign atom
explicitly requires every auxiliary search endpoint to lie inside the
small critical cap. The accepted manifest declares

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
g_N^2=1/\log N,\quad \beta_N=4\log N,
\]

\[
m_N^-=-1/2592,
\qquad
m_N^+=1+2\,24^{12N^4}N^{192N^4}(416N)^{4N/3}.
\]

The interval between these endpoints lies in the proved all-mass
normalization domain m greater than minus one. The complete numerator
and normalized source amplitudes are real continuous there.

The literal criterion therefore permits the existing bounded award
for the positive endpoint. This interpretation does not extend the
original critical-mass prescription: B08.3.5 must still place its
actual root or controlled-residual witness in

\[
[-1/2592,1/2592].
\]

Even if a negative lower endpoint were proved, an intermediate-value
argument over the enlarged interval would not alone locate a root in
that cap. The determinant must also be nonzero at the selected mass,
or at the selected nearby residual witnesses. The full residual
condition is

\[
\widehat\delta_N(m_N)\ne0,
\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\]

No nonzero tuning slope, uniqueness, stronger convergence rate or
uniform bound on the mixing parameter is added by this audit.

## 3. Independent check of the inherited coefficient chain

The numerator source is
`b08_actual_tuning_20261128/tuning/sources/full_ward_numerator_calibration.md`.
The determinant source is
`b08_physical_conditioning_20261128/inputs/absolute_original_determinant_anchor.md`.
Their full spinor traces retain all original electric and magnetic planes.
Their gauge coefficients have complete neutral/adjoint transfer trace
representations, with positive magnetic and negative electric signs.
The trace powers account for all temporal steps and the intermediate
color space carries the original adjoint temporal line, not an added
dynamical field.

In those sources' notation, direct substitution of the complete leading
spinor rows gives

\[
\begin{aligned}
[m^{12N^4-2t}]P_N
&=(E(t-1)-B(t-1))E(t-1)\\
&\quad-(-E(t-1)-B(t-1))(-E(t-1))\\
&=-2B(t-1)E(t-1)>0,\\
[m^{12N^4-2t-1}]\widehat\delta_N
&=-4B(t)E(t-1)>0.
\end{aligned}
\]

The exact constants in the imported full-transfer lower bounds produce
288 and 3072, respectively, with common denominator and exponential
factor

\[
\frac{e^{-48\beta_NN^4}}
 {(10816\beta_N^2)^{2N/3}}
=\frac1{N^{192N^4}(416\log N)^{4N/3}}.
\]

The degree claims follow because these leading coefficients are strictly
nonzero. They are coefficients of the complete mass polynomials;
lower-degree paths and the opposite thermal orientation remain in the
polynomials. The proofs use no inverse at a physical kernel stratum.

The numerator degree is even. Its positive leading coefficient gives
positive signs at both sufficiently large positive and negative mass;
it does not force any real zero or a negative-side signal. This also
prevents extracting the missing negative sign merely from mass parity.

## 4. Independent check of the new full-polynomial endpoint

On the auxiliary complex circle of radius 16, the four full paired
Wilson hops each have norm one, including the temporal seam. Hence

\[
\|D_W(0)\|\le8,
\qquad \|D_W(m)^{-1}\|\le1/8,
\qquad \|D_W(m)\|\le24.
\]

Each complete four-leaf clover has norm at most one. The complete
six-plane source has squared Hilbert–Schmidt row norm at most96.
Spatial translation invariance is applied after integration; it turns
the original point/sheet pairing into the two-sheet pairing divided
by N cubed. The row norm squared of either full sheet is at most
96 N cubed, giving the unnormalized amplitude bound

\[
\frac{96N^3}{N^3}\frac18\,24^{6N^4}
=12\,24^{6N^4}.
\]

The centered difference has total absolute coefficient one. Each
original product keeps two independently integrated amplitudes.
The full numerator and determinant therefore obey the circle bound

\[
|P_N(m)|,\ |\widehat\delta_N(m)|\le288\,24^{12N^4}.
\]

Cauchy's formula bounds every lower coefficient. Their absolute sum
is less than

\[
288\,24^{12N^4}\sum_{k=0}^{\infty}16^{-k}
=\frac{1536}{5}\,24^{12N^4}
<512\,24^{12N^4}.
\]

Multiplying the common smaller leading-coefficient floor by the
chosen endpoint minus one gives

\[
576\,24^{12N^4}
\left(\frac N{\log N}\right)^{4N/3}
>512\,24^{12N^4}.
\]

Thus all lower coefficients are dominated at the declared endpoint.
The original normalized partition is positive for every real m
greater than minus one by the full positive thermal-transfer mass
comparison, and obeys its published explicit floor. The upper
Pfaffian bound is (m plus eight) to the power six N to the fourth.
Dividing the raw endpoint margins by that squared upper bound gives
the displayed normalized margins in the accepted proof.

No mathematical error was found in these compositions or their stated
domains. This audit imports the previously reviewed full thermal
transfer construction and its exact original normalization; it does
not independently reconstruct that whole older theorem or count its
credit again. No interacting numerical Haar integral was executed.

## 5. First missing statements after the accepted positive endpoint

For the declared sign route, the next actual missing assertion is

\[
P_N(-1/2592)<0
\]

at every required cutoff on the same logarithmic coupling family,
with a strict complete-source margin. A positive upper-side coefficient
bound does not control that value. A uniform positive margin for the
actual determinant on a set containing a selected cap root would
then discharge admissibility; alternatively one may directly construct
the original regular residual sequence. All original source contacts,
full clover terms, thermal images, Pfaffian polynomials and the two
independent gauge histories must remain in either proof.

The latest existing complete-current coefficient and local derivative
estimates are useful inputs but supply no such negative sign, cap-root
localization or same-mass determinant margin by themselves. Those are
the precise remaining research obligations, without any rubric change.

Signed: `/root/scope_audit`, distinct internal AI review.
