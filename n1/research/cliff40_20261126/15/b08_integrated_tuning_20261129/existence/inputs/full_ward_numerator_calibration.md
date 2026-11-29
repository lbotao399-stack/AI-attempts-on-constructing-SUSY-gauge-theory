# The complete original Ward numerator and its mass response

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/mass_domain_research`. Scientific input:
`30810e06fc34b9fec1fdde22d1fe6f96723cf292`, PR 166, Issue 149.

**Status: bounded new calculation for distinct internal analytic review.**
The new results are the exact degree and positive highest mass coefficient
of the original Ward numerator, and those of its exact quotient-response
numerator. No critical mass, common-root exclusion, compatible interacting
trajectory, or additional milestone credit is asserted.

The six imported files, immutable commits, Git blob hashes, SHA-256 hashes
and exact lengths are in [source_registry.json](source_registry.json).
The original [condition and response](sources/original_condition.md),
[current](sources/current_and_ward.md),
[separated degrees](sources/original_ward_running_domains.md), and
[physical normalization](sources/wilson_mass_normalization.md) are retained.
The [accepted determinant anchor](sources/absolute_original_determinant_anchor.md)
at `5e00d7b396f2292603f10d290053175e56e2f2a2` supplies its full-transfer
coefficient inequalities. That transfer theorem is an imported input,
not a second new proof here.

## 1. Exact statement

Use the original theta-zero compact Wilson--Majorana integral, complete
four-leaf curvature, all four spinor output positions, periodic gauge
links and spatial fermions, and antiperiodic temporal fermions. Keep

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
\beta=4/g^2\ge4,\qquad \varepsilon=1/2592.
\tag{1}
\]

The original notation is

\[
\begin{aligned}
P&=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,\\
\widehat\delta&=\widehat c_1\widehat\tau_2-
                    \widehat c_2\widehat\tau_1=Z_N^2\delta,\\
\mathfrak m&=\frac{P}{\widehat\delta}.
\end{aligned}
\tag{2}
\]

Each product in (2) means the product of two independently integrated
original amplitudes. The definition of \(\mathfrak m\) on the physical
signed cap requires \(\widehat\delta\ne0\).

The functions \(E(u)\) and \(B(u)\) are precisely the coefficient
integrals already defined in the accepted anchor, equations (10)--(13):
the complete unnormalized Wilson gauge integrals of, respectively, the
three electric and the three magnetic clover contractions across the
original straight adjoint temporal line. They retain all clover leaves
and color sums. They are coefficients of the original mass polynomial;
they are not finite-mass replacement measures.

**Theorem.** At every pair \((N,\beta)\) in (1),

\[
\boxed{\begin{aligned}
\deg_m P&=12N^4-2t,\\
[m^{12N^4-2t}]P&=-2B(t-1)E(t-1)>0,\\
[m^{12N^4-2N/3}]P
&\ge\frac{288e^{-48\beta N^4}}
              {(10816\beta^2)^{2N/3}}>0.
\end{aligned}}
\tag{3}
\]

Square brackets denote the coefficient of the displayed power of the
original bare mass. The numerator of the original mass derivative obeys

\[
\boxed{\begin{aligned}
\deg_m\big((\partial_mP)\widehat\delta
                 -P\partial_m\widehat\delta\big)
 &=24N^4-4t-2,\\
[m^{24N^4-4t-2}]
\big((\partial_mP)\widehat\delta
                 -P\partial_m\widehat\delta\big)
 &=8B(t-1)B(t)E(t-1)^2\\
 &\ge\frac{884736e^{-96\beta N^4}}
              {(10816\beta^2)^{4N/3}}>0.
\end{aligned}}
\tag{4}
\]

In particular neither polynomial is identically zero at any
\(\beta\ge4\). These highest-coefficient signs are not signs of the
polynomials at a mass in \([-\varepsilon,\varepsilon]\).

## 2. The complete current algebra and spin traces

For the original fields the Clifford relation gives the exact identity

\[
S_0=\gamma_0\chi-2T_0,
\qquad T_0=\gamma_0\chi^E,
\qquad \chi=\chi^E+\chi^B.
\tag{5}
\]

Indeed, \(\gamma_0\gamma_i\gamma_0=-\gamma_i\) for every electric
plane, while \(\gamma_i\gamma_j\gamma_0=\gamma_0\gamma_i\gamma_j\)
for every magnetic plane. The original linear readouts
\(\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G)\) and
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\)
therefore give, before or after multiplying by \(Z_N\),

\[
\begin{aligned}
s_1&=\ell_2(\mathcal G^{\partial_0^c\chi})-2\tau_1,\\
s_2&=\ell_1(\mathcal G^{\partial_0^c\chi})-2\tau_2,\\
\tau_1&=\ell_2(\mathcal G^{\partial_0^c\chi^E}),\\
\tau_2&=\ell_1(\mathcal G^{\partial_0^c\chi^E}).
\end{aligned}
\tag{6}
\]

Every \(\mathcal G\) in (6) retains the original full probe
\(\chi(0)\). Substitution, including both cancellations, yields

\[
\begin{aligned}
\frac{P}{Z_N^2}
={}&\ell_1(\mathcal G^{\partial_0^c\chi})\tau_1
    -\ell_2(\mathcal G^{\partial_0^c\chi})\tau_2\\
={}&\ell_1(\mathcal G^{\partial_0^c\chi^B})
     \ell_2(\mathcal G^{\partial_0^c\chi^E})
   -\ell_2(\mathcal G^{\partial_0^c\chi^B})
     \ell_1(\mathcal G^{\partial_0^c\chi^E}).
\end{aligned}
\tag{7}
\]

This is an identity between complete original amplitudes. In particular
it supplies no sign for the mixed determinant at finite mass.

The imported separated-degree proof gives

\[
\deg_m\widehat c_i\le6N^4-t-1,\qquad
\deg_m\widehat s_i,\ \deg_m\widehat\tau_i\le6N^4-t.
\tag{8}
\]

At the highest possible mass degree, the earlier slice of the centered
difference has separation \(t-1\) and coefficient \(-1/2\).
The later slice has separation \(t+1\), so its maximal degree is two
less. The unique shortest temporal walk at separation \(t-1\) has the
actual Wilson spin matrix

\[
\frac{I+\gamma_0}{2}.
\tag{9}
\]

All other walks remain in lower coefficients. In particular the
oppositely oriented path has length \(N-t+1>t-1\); its thermal sign
has not been discarded. The oriented vacuum Pfaffian has highest
coefficient one at degree \(6N^4\). These are polynomial coefficient
identities, also on backgrounds where a finite-mass Dirac inverse is
undefined.

For the \(S_0\) sink, the full trace is

\[
-\operatorname{tr}\!\left(
 \Gamma\gamma_\rho\gamma_\sigma\gamma_0
 \frac{I+\gamma_0}{2}\gamma_\mu\gamma_\nu\right),
\qquad \Gamma=I,\gamma_0.
\tag{10}
\]

The original Majorana pairing gives the minus sign: for the bivector
at the probe,
\((\gamma_\mu\gamma_\nu)^T=-C\gamma_\mu\gamma_\nu C^{-1}\).
Since \(\gamma_0(I+\gamma_0)/2=(I+\gamma_0)/2\), the trace in (10)
equals the original \(\chi\)-sink trace, with all four spinor rows
retained. Its complete list, including the \(T_0\) traces needed in
the same coefficient, is

\[
\begin{array}{c|cc}
\text{sink curvature and probe curvature}&\Gamma=I&\Gamma=\gamma_0\\\hline
S_0:\ F_{0i},F_{0i}&2&-2\\
S_0:\ F_{ij},F_{ij}&2&2\\
S_0:\ \text{unequal planes}&0&0\\
T_0:\ F_{0i},F_{0i}&-2&2\\
T_0:\ \text{unequal planes}&0&0.
\end{array}
\tag{11}
\]

Consequently, retaining the signs of the centered difference,

\[
\begin{aligned}
[m^{6N^4-t}]\widehat s_1
 &=-E(t-1)-B(t-1),\\
[m^{6N^4-t}]\widehat s_2
 &= E(t-1)-B(t-1),\\
[m^{6N^4-t}]\widehat\tau_1&=E(t-1),\\
[m^{6N^4-t}]\widehat\tau_2&=-E(t-1).
\end{aligned}
\tag{12}
\]

The last two equations are replays of the imported coefficient result.
The first two are the new \(S_0\) calculation. The original \(P\)
therefore has coefficient

\[
\begin{aligned}
[m^{12N^4-2t}]P
={}&(E(t-1)-B(t-1))E(t-1)\\
 &-(-E(t-1)-B(t-1))(-E(t-1))\\
={}&-2B(t-1)E(t-1).
\end{aligned}
\tag{13}
\]

The products in (13) still come from independent gauge histories.
No same-history product has been substituted for them.

## 3. Absolute constants and the original defect response

For \(2\le u\le N/2\), equations (20), (25), (29), (32), (35) and (37) of the
accepted full-transfer proof imply

\[
\begin{aligned}
B(u)&\ge
\frac{[(3/4)e^{-36\beta N^3}]^{N-u-1}}{4^{N-u-2}}>0,\\
-E(u)&\ge
\frac{[3e^{-36\beta N^3}/(169\beta^2)]^{N-u-1}}
     {36^{N-u-2}}>0.
\end{aligned}
\tag{14}
\]

Both apply to \(u=t-1\). Thus the complete calculation is

\[
\begin{aligned}
-2B(t-1)E(t-1)
&\ge
\frac{2(3/4)^{N-t}[3/(169\beta^2)]^{N-t}
       e^{-72\beta N^3(N-t)}}
     {4^{N-t-1}36^{N-t-1}}\\
&=\frac{288e^{-72\beta N^3(N-t)}}
          {(10816\beta^2)^{N-t}}\\
&=\frac{288e^{-48\beta N^4}}
          {(10816\beta^2)^{2N/3}}.
\end{aligned}
\tag{15}
\]

Equations (8), (13), and (15) prove (3), including exact degree.

The exact original Ward identity
\(\widehat b_i=-\widehat s_i-m\widehat c_i\), with its complete
linear and cubic defect, also computes

\[
\begin{aligned}
[m^{6N^4-t}]\widehat b_1
 &=E(t-1)+B(t-1)-2E(t)-2B(t),\\
[m^{6N^4-t}]\widehat b_2
 &=B(t-1)-E(t-1)-2B(t)+2E(t),\\
[m^{12N^4-2t}]
(\widehat b_1\widehat\tau_2-\widehat b_2\widehat\tau_1)
 &=-2E(t-1)\big(B(t-1)-2B(t)\big).
\end{aligned}
\tag{16}
\]

The expression in the last line may vanish; no degree or sign for it
is asserted. Equation (16) is a consequence of the full Ward identity,
so it does not omit the four-gluino contribution of the cubic defect.

For the exact mass response and an insertion \(\Phi\) with no explicit
\(m\) dependence, the original Berezin identity
\(\partial_m\widehat\Phi=-\widehat{\Phi\Sigma}\) remains valid
for all source degrees and all kernel strata. Applying it to (2) gives

\[
\partial_m\mathfrak m
=\frac{(\partial_mP)\widehat\delta-P\partial_m\widehat\delta}
       {\widehat\delta^2}.
\tag{17}
\]

The numerator in (17) is not formed using an averaged Dirac inverse.
It contains the complete mass-inserted original amplitudes. Combining
(13) with the imported
\([m^{12N^4-2t-1}]\widehat\delta=-4B(t)E(t-1)\), its highest
coefficient is

\[
\begin{aligned}
&\big((12N^4-2t)-(12N^4-2t-1)\big)\\
&\qquad\times[-2B(t-1)E(t-1)][-4B(t)E(t-1)]\\
&=8B(t-1)B(t)E(t-1)^2>0.
\end{aligned}
\tag{18}
\]

Multiplying the lower bound (15) by the accepted determinant lower
coefficient gives
\(288\times3072=884736\), proving (4). In particular the rational
continuation determined by the original polynomials has the exact limits

\[
\lim_{m\to+\infty}\frac{P(m)}{m\widehat\delta(m)}
=\lim_{m\to+\infty}
\frac{(\partial_mP)\widehat\delta-P\partial_m\widehat\delta}
     {\widehat\delta^2}
=\frac{B(t-1)}{2B(t)}>0.
\tag{19}
\]

These limits are coefficient consequences, not information about the
signed-cap mass or its derivative.

## 4. What the numerator calculation does and does not supply

The physical critical masses, if any, are the real zeros of \(P\)
where \(\widehat\delta\ne0\). There are at most
\(12N^4-2t\) such distinct masses. Both the numerator degree and the
degree of (17)'s numerator are even. A positive highest coefficient
does not force a real zero or a finite-mass derivative sign.

The original current identity does not exclude common zeros of
\(P\) and \(\widehat\delta\). At such a point, the two original
coefficient vectors may both be dependent on the current vector.
Equation (7) exhibits the mixed determinant for which a further
physical sign or nondegeneracy statement would be needed. Faithfulness
of a complete \(\chi\) self-correlation does not by itself supply
that statement. The imported transfer signs in (14) apply to highest
coefficients, not to the finite-mass mixed determinant in (7).

The following exact algebraic fixture checks this logical obstruction.
It is **not a Wilson measure, a reduced field calculation, or a claim
that the physical model has a common zero**. It tests only the proposed
inference from the degree bounds, highest coefficients and Ward algebra.
In this paragraph assign polynomial data by

\[
\begin{aligned}
\widehat c_1&=2(E(t)+B(t))m^{6N^4-t-1},\\
\widehat c_2&=2(B(t)-E(t))m^{6N^4-t-1},\\
\widehat\tau_1&=E(t-1)m^{6N^4-t},\\
\widehat\tau_2&=-E(t-1)m^{6N^4-t},\\
\widehat s_1&=-(E(t-1)+B(t-1))(m+2\varepsilon)m^{6N^4-t-1},\\
\widehat s_2&=(E(t-1)-B(t-1))(m+2\varepsilon)m^{6N^4-t-1},\\
\widehat b_i&=-\widehat s_i-m\widehat c_i.
\end{aligned}
\tag{20}
\]

Every degree bound and every coefficient in (12), (13), (16), and
the accepted determinant coefficient is preserved, even if the values
\(E(t),E(t-1),B(t),B(t-1)\) are kept equal to the actual physical
coefficient integrals. Nevertheless direct multiplication gives

\[
\begin{aligned}
\widehat\delta&=-4B(t)E(t-1)m^{12N^4-2t-1},\\
P&=-2B(t-1)E(t-1)(m+2\varepsilon)m^{12N^4-2t-1},\\
\frac{P}{\widehat\delta}
 &=\frac{B(t-1)}{2B(t)}(m+2\varepsilon)
 \ge\frac{B(t-1)}{2B(t)}\varepsilon>0
 \quad(-\varepsilon\le m\le\varepsilon,\ m\ne0),\\
\lim_{m\to0}\frac{P}{\widehat\delta}
 &=\frac{B(t-1)}{B(t)}\varepsilon>0.
\end{aligned}
\tag{21}
\]

Thus even an exact numerator zero at \(m=0\), together with the
highest-coefficient calibrations and all their root-free subintervals,
does not establish an admissible critical mass. The fixture also obeys
the positive highest coefficient (4); its quotient derivative is the
positive constant \(B(t-1)/(2B(t))\). Positivity of that derivative
alone still does not supply endpoint signs. This fixture does not test
the additional dynamical statements of the complete Wilson theory.

More generally, near a common zero, compare the first nonzero Taylor
derivative orders of the original \(P\) and \(\widehat\delta\).
Equal orders give the nonzero ratio of those derivatives. A larger
numerator order gives a zero limit; a smaller numerator order gives a
pole. The original condition still excludes the common-zero point
itself. This follows by factoring the first nonzero Taylor powers;
it does not require a conjecture about a resultant.

## 5. The exact remaining normalized estimate

For an interval \([m_-,m_+]\subset[-\varepsilon,\varepsilon]\) of
positive length, let \(J\) be the subinterval produced by the accepted
determinant anchor. Its length is at least
\((m_+-m_-)/(2(12N^4-2N/3))\). At every mass of \(J\), the
complete physical quotient satisfies

\[
\begin{aligned}
N|\mathfrak m(m)|
&=N\frac{|P(m)|/Z_N(m)^2}{|\delta(m)|}\\
&\le
\frac{N(10816\beta^2)^{2N/3}(8+1/2592)^{12N^4}e^{48\beta N^4}}
     {3072}\\
&\quad\times
\left(\frac{4(12N^4-2N/3)}{m_+-m_-}\right)^{12N^4-2N/3-1}
\frac{|P(m)|}{Z_N(m)^2}.
\end{aligned}
\tag{22}
\]

This is an imported-calibration corollary and an exact sufficient
estimate at the original normalization; it is not a separate new lemma.
To obtain a trajectory by (22), masses must lie in these calibrated
intervals and the displayed upper bound must tend to zero on the fixed
running law \(\beta_N=4\log N/K_0\). Neither condition is supplied
by (3) or (4). No replacement of the physical denominator by a
source-free or single-history quantity is permitted.

The [compact-root theorem](sources/compact_ward_root.md) supplies an
ordered weak-coupling limit at each fixed period. It does not supply a
uniform coupling threshold for \(g_N^2=K_0/\log N\). A different
diagonal coupling sequence would not close this prescribed trajectory.

## 6. Verification and novelty boundary

[verify_full_ward_numerator_calibration.py](verify_full_ward_numerator_calibration.py)
checks the pinned dependency bytes, complete Clifford and Majorana
identities, all 72 \(S_0\) plane/readout traces, all 72 \(\chi\)
traces, all 36 \(T_0\) traces, centered-difference coefficients,
defect identities, exact constants, response degrees and the obstruction
fixture. The finite spin matrices retain all four rows. The fixture is
identified separately from the physical calculation in the output.

New: equations (3), (4), (12)'s first two lines, and their complete
coefficient calculation. Exact corollaries: (16) and (19).
Imported: the transfer inequalities, determinant anchor and physical
partition bounds. Explanatory algebra without a separate advance claim:
(5)--(7), the counterexample (20)--(21), and the normalized criterion
(22). The checker does not integrate the original Wilson theory or
certify the all-period transfer theorem. Original B08 remains open.
