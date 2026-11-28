# Four original selfcorrelations give a quantitative Ward-conditioning certificate

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/normalization.
Task: cliff40-15, Issue 149; original Wilson–Majorana B08.2.2.2.
Exact input: 201720ebb3bd51c92b7aa53740ef96082a27a7e5.
Output scope: continuation40p33/normalization.
The first missing estimate remains a sufficient absolute conditioning margin on the actual tuning domain.

## 1. New bound on the unchanged original law

Retain the original compact gauge integral, one full adjoint Majorana field,
the complete clover spinor, the physical Gauss constraint, periodic gauge and
spatial spin, antiperiodic temporal spin, the complete partition, and the two
original readouts. All products below multiply amplitudes after their independent
complete integrations. The meanings of \(c_i,\tau_i,s_i\) are those of
[the original condition](inputs/original_condition.md).
The complete-current spectral theorem and its source conventions are
[the inherited Wronskian theorem](inputs/physical_current_discrete_wronskian.md).
The strict positivity of every displayed \(c_2\) is
[the inherited faithfulness theorem](inputs/full_physical_chi_faithfulness.md).

For
\[
12\mid N,\qquad N\ge36,\qquad \beta=4/g^2>0,\qquad |m|\le1/2592,
\tag{1}
\]
the new inequality is
\[
\boxed{\begin{aligned}
&\bigl(c_1\partial_0^c c_1-c_2\partial_0^c c_2\bigr)(N/3)\\
&\quad\ge
\frac{192}{N}\,
\frac{
 \left[
 \tfrac12c_2(N/2)\bigl(c_2(N/3)+c_2(N/2)\bigr)
       -c_2(5N/12)^2
 \right]^2}
 {c_2(N/2)\bigl[c_2(N/6)+4c_2(N/3)+3c_2(N/2)\bigr]} .
\end{aligned}}
\tag{2}
\]
The expression in square brackets in the numerator is nonnegative.
It is strictly positive exactly when the complete marked current occupies
at least two distinct absolute transfer-energy differences. This is a
criterion on the actual selfcorrelations; no spectral gap is assumed.

Every separation in (2) is an original integer time between \(N/6\) and
\(N/2\). In particular no shortened partition, altered spin structure,
field restriction, changed probe, or continuum time derivative occurs.
Condition (1) includes negative masses throughout the original signed cap;
there is no condition \(m+g^2/146279772979200>0\).

## 2. Complete spectral derivation and the constant 192

Use only the inherited complete coefficients \(a_j,b_j,E_j\):
\[
 c_1(t)=\sum_j a_j\sinh[(N/2-t)E_j],\qquad
 c_2(t)=\sum_j b_j\cosh[(N/2-t)E_j],
 \qquad b_j\ge |a_j|,\quad E_j\ge0.
\tag{3}
\]
All degeneracies, zero-energy terms and both thermal orientations are retained.
The inherited positive pair identity gives
\[
\bigl(c_1\partial_0^c c_1-c_2\partial_0^c c_2\bigr)(N/3)
\ge
\sum_{E_i<E_j} b_i b_j
 (\sinh E_j-\sinh E_i)
 \sinh\!\left[\frac N6(E_j-E_i)\right].
\tag{4}
\]
The diagonal spinor-polarization terms remain nonnegative in the complete
identity; inequality (4) does not replace the source or its measure.

Expansion of the full products gives the exact moment identity
\[
\begin{aligned}
&\tfrac12c_2(N/2)\bigl(c_2(N/3)+c_2(N/2)\bigr)
       -c_2(5N/12)^2\\
&\qquad=
\sum_{E_i<E_j}b_i b_j
 \left[
 \cosh\!\left(\frac{NE_j}{12}\right)
 -\cosh\!\left(\frac{NE_i}{12}\right)
 \right]^2 .
\end{aligned}
\tag{5}
\]
Here the second moment uses \(2\cosh^2 u=1+\cosh(2u)\).
Since \(\cosh u\) is strictly increasing for nonnegative \(u\), the equality
claim following (2) follows from (5).

For each retained pair \(E_i<E_j\), the elementary inequalities
\[
\begin{aligned}
\sinh E_j-\sinh E_i&\ge E_j-E_i,\\
\sinh\!\left[\frac N6(E_j-E_i)\right]
 &\ge \frac N6(E_j-E_i),\\
\cosh\!\left(\frac{NE_j}{12}\right)
-\cosh\!\left(\frac{NE_i}{12}\right)
 &\le\frac N{12}(E_j-E_i)\cosh\!\left(\frac{NE_j}{12}\right)
\end{aligned}
\tag{6}
\]
give
\[
\begin{aligned}
&\frac{\left[
\cosh(NE_j/12)-\cosh(NE_i/12)
\right]^4}
 {(\sinh E_j-\sinh E_i)\sinh[N(E_j-E_i)/6]}\\
&\quad\le\frac N{24}
 \left[\cosh(NE_j/12)-\cosh(NE_i/12)\right]^2
 \cosh^2(NE_j/12)\\
&\quad\le\frac N{24}
 \left[\cosh^4(NE_i/12)+\cosh^4(NE_j/12)\right].
\end{aligned}
\tag{7}
\]
Apply Cauchy–Schwarz to the complete sum in (5), with the positive factor
in (4) as its first squared weight. The second squared weight is bounded by
\[
\begin{aligned}
&\frac N{24}\sum_{E_i<E_j}b_i b_j
 \left[\cosh^4(NE_i/12)+\cosh^4(NE_j/12)\right]\\
&\qquad\le
\frac N{24}\left(\sum_j b_j\right)
 \left(\sum_j b_j\cosh^4(NE_j/12)\right)\\
&\qquad=
\frac N{192}\,
c_2(N/2)\bigl[c_2(N/6)+4c_2(N/3)+3c_2(N/2)\bigr].
\end{aligned}
\tag{8}
\]
The last equality is \(8\cosh^4 u=\cosh(4u)+4\cosh(2u)+3\).
Equations (4), (5) and (8) prove (2).

All the moments in (8) are finite original two-step source traces at
separations admitted by (1). Hence their complete nonnegative sums, and
Cauchy–Schwarz on those sums, are justified directly. No finite spectral
restriction is used to define the theorem.

### Every original period, including odd periods

There is also a bound for every \(3\mid N,\ N\ge36\), with the same other
assumptions in (1). In particular it covers periods that are powers of three.
Every floor sign below means the greatest integer not exceeding its argument.
The explicit bound is
\[
\boxed{\begin{aligned}
&\bigl(c_1\partial_0^c c_1-c_2\partial_0^c c_2\bigr)(N/3)\\
&\quad\ge
\frac{N}{96\lfloor N/12\rfloor^2}\,
\frac{\Bigl\{
c_2(\lfloor N/2\rfloor)
\bigl[
 c_2(\lfloor N/2\rfloor-2\lfloor N/12\rfloor)
+c_2(\lfloor N/2\rfloor+2\lfloor N/12\rfloor)
+2c_2(\lfloor N/2\rfloor)
\bigr]\\
&\hspace{43mm}
-\bigl[
 c_2(\lfloor N/2\rfloor-\lfloor N/12\rfloor)
+c_2(\lfloor N/2\rfloor+\lfloor N/12\rfloor)
\bigr]^2
\Bigr\}^{\,2}}
{c_2(\lfloor N/2\rfloor-1)\,
 c_2(\lfloor N/2\rfloor-4\lfloor N/12\rfloor-1)} .
\end{aligned}}
\tag{8a}
\]
The expression in braces is nonnegative. Both denominator times are at least
four: the earlier one is at least \(N/6-3/2\), and it is an integer.
All displayed times are at most \(N-4\).

To check the parity issue exactly, the symmetric average at distance
\(\lfloor N/12\rfloor\) from \(\lfloor N/2\rfloor\) is
\[
\begin{aligned}
&\frac{
c_2(\lfloor N/2\rfloor-\lfloor N/12\rfloor)
+c_2(\lfloor N/2\rfloor+\lfloor N/12\rfloor)}{2}\\
&\quad=
\sum_j b_j
\cosh\!\left[(N/2-\lfloor N/2\rfloor)E_j\right]
\cosh\!\left[\lfloor N/12\rfloor E_j\right].
\end{aligned}
\tag{8b}
\]
Use the same identity at twice that distance. One quarter of the braces
in (8a) is the complete variance sum (5), now with the positive coefficients
\(b_j\cosh[(N/2-\lfloor N/2\rfloor)E_j]\).
The pair estimate (7), with \(N/12\) replaced by \(\lfloor N/12\rfloor\),
has constant \(6\lfloor N/12\rfloor^2/N\).
Cauchy–Schwarz therefore has the second factor
\[
\begin{aligned}
&\frac{6\lfloor N/12\rfloor^2}{N}
\left\{\sum_j b_j
\cosh^2[(N/2-\lfloor N/2\rfloor)E_j]\right\}\\
&\quad\times
\left\{\sum_j b_j
\cosh^2[(N/2-\lfloor N/2\rfloor)E_j]
\cosh^4[\lfloor N/12\rfloor E_j]\right\}.
\end{aligned}
\tag{8c}
\]
Since \(0\le N/2-\lfloor N/2\rfloor\le1/2\), the two sums in (8c) are
bounded by the two denominator readouts in (8a). Indeed
\(\cosh^2 u\le\cosh(2u)\),
\(\cosh^4 u\le\cosh(4u)\), and
\(\cosh u\cosh v\le\cosh(u+v)\) for nonnegative arguments.
Dividing by (8c), and accounting for the square of the factor \(1/4\),
gives exactly \(N/[96\lfloor N/12\rfloor^2]\).
No half-integer physical insertion was introduced; (8b) uses only the
two displayed original integer-time readouts.

## 3. An explicit certificate on a numerator-small search domain

The following part uses the already proved exact identities, and does not
claim them as new:
\[
\begin{aligned}
c_1(s_2\tau_1-s_1\tau_2)
 +(\partial_0^c c_2)(c_1\tau_2-c_2\tau_1)
 &=\tau_1(c_1\partial_0^c c_1-c_2\partial_0^c c_2),\\
c_2(s_2\tau_1-s_1\tau_2)
 +(\partial_0^c c_1)(c_1\tau_2-c_2\tau_1)
 &=\tau_2(c_1\partial_0^c c_1-c_2\partial_0^c c_2).
\end{aligned}
\tag{9}
\]
All unlabelled readouts in this section are at \(N/3\).
The triangle inequality for the two original real readouts gives
\[
\begin{aligned}
|c_1\tau_2-c_2\tau_1|
\sqrt{|\partial_0^c c_1|^2+|\partial_0^c c_2|^2}
\ge{}&
 (c_1\partial_0^c c_1-c_2\partial_0^c c_2)
       \sqrt{|\tau_1|^2+|\tau_2|^2}\\
&-|s_2\tau_1-s_1\tau_2|\sqrt{|c_1|^2+|c_2|^2}.
\end{aligned}
\tag{10}
\]
Consequently, if the bracket in (5) is positive,
\(|\tau_1|^2+|\tau_2|^2>0\), and the independently defined search domain obeys
\[
\begin{aligned}
&|s_2\tau_1-s_1\tau_2|\sqrt{|c_1|^2+|c_2|^2}\\
&\quad\le\frac{96}{N}
 \frac{\left[
 \tfrac12c_2(N/2)(c_2(N/3)+c_2(N/2))-c_2(5N/12)^2
 \right]^2}
 {c_2(N/2)[c_2(N/6)+4c_2(N/3)+3c_2(N/2)]}
 \sqrt{|\tau_1|^2+|\tau_2|^2},
\end{aligned}
\tag{11}
\]
then the original physical determinant has the absolute lower bound
\[
\boxed{\begin{aligned}
|c_1\tau_2-c_2\tau_1|\ge{}&
\frac{96}{N}
 \frac{\left[
 \tfrac12c_2(N/2)(c_2(N/3)+c_2(N/2))-c_2(5N/12)^2
 \right]^2}
 {c_2(N/2)[c_2(N/6)+4c_2(N/3)+3c_2(N/2)]}\\
&\times
 \frac{\sqrt{|\tau_1|^2+|\tau_2|^2}}
 {\sqrt{|\partial_0^c c_1|^2+|\partial_0^c c_2|^2}}>0 .
\end{aligned}}
\tag{12}
\]
The last denominator cannot vanish because (2) is then strict. At an exact
original Ward-numerator zero the coefficient \(96/N\) in (12) improves
to \(192/N\). Neither (11) nor the hypotheses use the Ward determinant
or divide by it. They can therefore be tested before defining the quotient.
For every other original period, use the complete explicit right-hand side
of (8a) in (10), and half that right-hand side in the sufficient smallness
condition. This gives the same noncircular certificate without an extra
divisibility assumption.

The cutoff dependence does not lose a power of the physical signal merely
by reducing to the four selfcorrelations. Multiplying (2) by \(N^9/g^4\)
and replacing every displayed \(c_2(t)\) inside its right-hand fraction
by its original canonically scaled value \(N^4c_2(t)/g^2\) leaves the exact
prefactor 192. A quantitative lower bound for that scaled four-time
expression, together with the original response ratio in (12), would
give a quantitative bound at the original \(g^4N^{-9}\) determinant scale.

## 4. Exact boundary of the advance

Equation (2) is an unconditional new original-model inequality on (1).
Equations (11)–(12) are a noncircular, directly calculable sufficient
conditioning certificate. They do not prove that the actual tuning search
domain satisfies their inequalities. In particular this work supplies no
positive lower bound for the four-time bracket along \(g_N^2=K_0/\log N\),
and no lower bound for the full electric-response pair there.
The complete auxiliary example in
[the inherited electric theorem](inputs/full_electric_wronskian_control.md)
has a strict two-energy bracket and a zero mixed determinant away from a
Ward zero; it remains a necessary negative control.

The root identity (9), spectral positivity (3)–(4), and full-current
faithfulness were already proved in the input and receive no new credit.
No B08.2.2.2 completion, no actual critical-domain inclusion, no
full trajectory, and no score increase are claimed.

A separate attempted strictness route was checked before deriving (2):
after stripping the exact smoothing factors, single-frequency saturation
suggests a diagonal Sylvester equation for the complete electric coefficient
derivative. It is not a proof on the physical space. Operator equality
there determines the Gauss-averaged kernel, and does not justify equality
of the unaveraged kernel used in that diagonal argument. The complete
point-split cubic coefficient can also require independent Fierz and ordering
checks. This unsuccessful inference is not used in any displayed bound.

## 5. Reproducible algebra and source pins

The companion verifier checks the imported complete source bytes, the exact
moment expansions, the inherited two-readout identities, both constants,
the full positive-pair expression, and exact rational spectral fixtures
including zero-energy and saturated single-frequency controls. Its finite
scalar fixtures test algebra and constants only. They are not evaluations
of the original Wilson gauge integral and do not prove a trajectory margin.
The author ran both commands below successfully. The frozen certificate
contains 48 grouped exact checks: four complete source-byte checks, ten
symbolic identities, thirty complete rational spectral fixtures (including
odd periods and powers of three), and four checks of complete 64-state,
six-mode auxiliary traces and their necessary negative controls.

Run from this directory:

```sh
python3 -I -B verify_four_time_conditioning.py --write
python3 -I -B verify_four_time_conditioning.py --check
```
