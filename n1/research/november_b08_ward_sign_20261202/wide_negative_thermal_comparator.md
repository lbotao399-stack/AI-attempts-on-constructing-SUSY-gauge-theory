# A negative full thermal comparison on the enlarged mass interval

Task cliff40-16 / B08; [Issue 150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150). Human operator: Li Botao. Derivation: OpenAI ChatGPT, GPT-6 Astra Pro, negative-endpoint research agent. This is a complete free Wilson–Maxwell comparison at the original physical clock, with a concrete tolerance for a future comparison to the actual signed ensemble. The original interacting lower-side sign is not established here.

## 1. Pinned observable and statement

Use the complete periodic Maxwell field-strength and antiperiodic Wilson–Majorana comparison of [finite_thermal_negative_ward.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8acf787e26b8e7dd12e973d5f33c1361e8da886e/n1/research/openai_november_reproduction_20261201/majorana_elimination/finite_thermal_negative_ward.md) and the exact mode formulas (1)–(2) of [finite_thermal_critical_mass.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8acf787e26b8e7dd12e973d5f33c1361e8da886e/n1/research/openai_november_reproduction_20261201/majorana_elimination/finite_thermal_critical_mass.md). Their complete spatial sums, both fermion arcs, both photon arcs, four-leaf clovers and the electric spatial-zero term are retained. The omitted constant Maxwell potential is precisely the comparator's existing prescription.

The earlier comparison on the small cap has positive numerator throughout that cap at \(N=36\). Here take the **different bare mass**
\[
m=-\frac12,\qquad 3\mid N,\quad N\ge36,\qquad t=N/3.
\tag{1}
\]
This calculation does not assert that this mass belongs to the previously proved critical-source or next-input domains.

The pinned mode formulas are exact residue identities for \(A>0\), with
nonzero displayed pole denominators. At (1) these hypotheses follow from
(7) and (14). We therefore extend those algebraic identities to this mass,
without importing a small-cap uniform asymptotic theorem outside its domain.

Write \(p_\sigma\), \(Q_\sigma\), \(\sigma=\pm1\), for the two reflected complete-current norms and electric–full mixed readings of the pinned source; \(\partial\) is its exact centered time difference. Its numerator identity is
\[
P=2\big[(\partial p_+)\partial Q_--(\partial p_-)\partial Q_+\big].
\tag{2}
\]
For the comparison proof, \(P\) and every row have the source's common positive color/spin and divided-clover unit removed and the free vacuum divided out. These are exactly the units of the pinned finite-sum verifier. Consequently, the dimensionless quantities below do not depend on that common unit. Section 6 states the comparison in the original raw numerator normalization.

Define the real two-row matrix by its explicit entries
\[
\begin{pmatrix}
\partial p_+/p_+&\partial Q_+/p_+\\
\partial p_-/p_-&\partial Q_-/p_-
\end{pmatrix}.
\tag{3}
\]
For **every** period in (1), its determinant is strictly negative and its smallest singular value is at least
\[
\frac{1}{60000000000000000}.
\tag{4}
\]
For \(36\le N<96\), the complete finite enclosures give the stronger bounds
\[
\frac{P}{2p_+p_-}<-\frac12,\qquad
\left\|\text{matrix (3)}\right\|_{\mathrm F}<3,\qquad
\sigma_{\min}\big(\text{matrix (3)}\big)>\frac16.
\tag{5}
\]
The Frobenius norm is the square root of the sum of the four squared real entries. For \(N\ge96\), the analytic proof below gives
\[
P\le-\frac4{25}\,N^{-8}2^{-2N/3}.
\tag{6}
\]
Equation (6) uses the explicitly specified comparison units, not an asserted lower bound for the original interacting raw numerator.

## 2. Exact folding of the original four temporal orientations

At a nonzero spatial momentum \(k=2\pi n/N\), use the source's variables
\[
y_i=1-\cos k_i,\quad w=\sum_{i=1}^3y_i,\quad
A=\frac12+w,\quad
2A\cosh E_{\rm f}=1+A^2+\sum_{i=1}^3\sin^2 k_i,
\]
\[
x=\frac{A-\cosh E_{\rm f}}{\sinh E_{\rm f}},
\qquad \cosh\omega=1+w.
\tag{7}
\]
The variables \(E,B,C\) denote exactly the electric, magnetic and mixed clover coefficients in source equation (1):
\[
E=(1+w/2)\sum_i(1-y_i/2)\,2(w-y_i),
\]
\[
B=\sum_{i<j}(1-y_i/2)(1-y_j/2)\,2(y_i+y_j),
\qquad C=B\frac{\sinh\omega}{\sinh E_{\rm f}}.
\tag{8}
\]
All are nonnegative, and \(E\ge B\). Indeed, for each pair, the electric coefficient of \(2y_i(1-y_j/2)\) is \(1+w/2\), whereas its magnetic coefficient is \(1-y_i/2\).

The original common positive factor for one spatial mode is
\[
a(k)=
\frac{N^{-3}}{4A\sinh\omega(1+e^{-NE_{\rm f}})(1-e^{-N\omega})}.
\tag{9}
\]
Let \(t_f=t\) for \(f=1\) and \(t_f=N-t\) for \(f=-1\), and analogously \(t_g\). Introduce the following three **exact scalar sums**, only to fold the four original orientations:
\[
u_{\rm e}(k)=\sum_{f,g=\pm1}
  \sinh(fE_{\rm f}+g\omega)e^{-t_fE_{\rm f}-t_g\omega},
\]
\[
v_{\rm e}(k)=\sum_{f,g=\pm1}
 fg\,\sinh(fE_{\rm f}+g\omega)e^{-t_fE_{\rm f}-t_g\omega},
\]
\[
u_{\rm o}(k)=\sum_{f,g=\pm1}
 f\,\sinh(fE_{\rm f}+g\omega)e^{-t_fE_{\rm f}-t_g\omega}.
\tag{10}
\]
All three are positive. Put \(h=N/2-t>0\). After extracting the same positive factor \(2e^{-N(E_{\rm f}+\omega)/2}\), the first two are respectively the sum and difference of
\[
\sinh(E_{\rm f}+\omega)\sinh[h(E_{\rm f}+\omega)],\quad
\sinh(E_{\rm f}-\omega)\sinh[h(E_{\rm f}-\omega)].
\]
The function \(\sinh z\,\sinh(hz)\) is even and strictly increasing for \(z>0\), and \(E_{\rm f}+\omega>|E_{\rm f}-\omega|\). The third is the sum of the corresponding expressions with the second hyperbolic sine replaced by hyperbolic cosine; \(\sinh z\cosh(hz)\) is odd and strictly increasing. This proves all three signs, including when \(E_{\rm f}-\omega<0\).

Define four full spatial sums in these same units:
\[
A_E=\sum_{k\ne0}a(k)[Eu_{\rm e}+Cv_{\rm e}]
       +\frac34\,\frac{p_+(0)-p_-(0)}2,
\qquad
A_B=\sum_{k\ne0}a(k)[Bu_{\rm e}+Cv_{\rm e}],
\]
\[
L_E=\sum_{k\ne0}a(k)xE u_{\rm o}
       -\frac34\,\frac{p_+(0)+p_-(0)}2,
\qquad
L_B=\sum_{k\ne0}a(k)xB u_{\rm o}.
\tag{11}
\]
The electric zero-spatial-mode terms are
\[
p_+(0)=\frac{6\,2^{-t}}{N^4(1+2^{-N})},
\qquad
p_-(0)=\frac{6\,2^{-(N-t)}}{N^4(1+2^{-N})}.
\tag{12}
\]
They come from the exact \(-1/N\) Fourier coefficient of the temporal electric clover after removing the photon zero mode, with its electric reflection sign. Their derivatives have multipliers \(-3/4,+3/4\). Here \(t-1\ge11\), while the coincident contact has support \(\{0,\pm1\}\) modulo \(N\), so the supports are disjoint. No electric zero-spatial mode is discarded.

Expanding source equation (1), with the exact centered multipliers, gives
\[
\partial Q_\sigma=-A_E+\sigma L_E,\qquad
\partial p_\sigma=-(A_E+A_B)+\sigma(L_E-L_B).
\]
Consequently the full two-history determinant is exactly
\[
\boxed{P=4(A_B L_E+A_E L_B).}
\tag{13}
\]
The two factors on each product are the already summed complete rows. They are not replaced by a single-mode product or a same-history average.

## 3. Six axial modes and the entire positive-sign remainder

For the rest of the analytic argument assume \(N\ge96\). The exact Wilson identity is
\[
2A\left(\cosh E_{\rm f}-\frac54\right)
  =\frac12 w+w^2-\sum_i y_i^2.
\]
It implies
\[
E_{\rm f}\ge\log2,\qquad
0\le E_{\rm f}-\log2\le\frac23w,\qquad
\sinh E_{\rm f}\ge\frac34.
\tag{14}
\]
For the upper bound, the right side is at most \(wA\); use
\(\cosh E_{\rm f}-\cosh(\log2)\ge(3/4)(E_{\rm f}-\log2)\).
Also \(|x|\le1\), by the exact spin-pole identity of the source.

Consider the six axial momenta with one component \(\pm2\pi/N\) and the others zero. Here
\[
\frac{8}{N^2}\le w=2\sin^2(\pi/N)\le\frac{20}{N^2}<\frac1{20},
\]
\[
E=4w(1+w/2),\quad B=4w(1-w/2),\quad
-x\ge\frac23,\quad a(k)\ge \frac{N^{-3}}{7\sqrt w}.
\tag{15}
\]
Indeed \(\cosh E_{\rm f}-A\ge3/4-w\), \(\sinh E_{\rm f}<1\) on this range, and the denominator in (9) is at most \(7\sqrt w\) before \(N^{-3}\).

At these six modes \(E_{\rm f}>\omega\). Each term of \(u_{\rm o}\) is positive, so retaining the forward-forward term gives
\[
u_{\rm o}\ge\frac34\,2^{-t}
             e^{-t(E_{\rm f}-\log2+\omega)}
          \ge\frac3{40}\,2^{-t}.
\tag{16}
\]
The last inequality follows from \(\omega\le2\pi/N\) and
\[
t(E_{\rm f}-\log2+\omega)
 \le\frac{40}{9N}+\frac{2\pi}{3}
 <\frac94,\qquad e^{9/4}<10.
\]
Moreover \(h(E_{\rm f}-\omega)>1\), so pairing each orientation with its reverse gives \(u_{\rm e}\ge u_{\rm o}/2\) on these modes. This uses \(\tanh 1>1/2\). Both \(Cv_{\rm e}\) terms are nonnegative.

Writing out the six contributions with (15)–(16), each negative \(xE\) or \(xB\) contribution has magnitude at least
\[
\frac{N^{-3}}{7\sqrt w}\cdot2w\cdot\frac3{40}\,2^{-t}
\ge\frac3{70}\,N^{-4}2^{-t}.
\]
Thus their combined negative contribution to **each** of \(L_E,L_B\) is at most
\[
-\frac9{35}\,N^{-4}2^{-t}.
\tag{17}
\]
Similarly their contributions to \(A_E,A_B\) are at least
\[
\frac{27}{140}\,N^{-4}2^{-t}>\frac1{10}N^{-4}2^{-t}.
\tag{18}
\]
Their forward-forward full-current contributions also give
\[
p_+,p_-\ge\frac{18}{35}N^{-4}2^{-t}>\frac12N^{-4}2^{-t}.
\tag{19}
\]

Discarding the other contributions in this last lower bound is legitimate
mode by mode. To check it directly, put \(q_i^2=2y_i\) and \(c_i=1-y_i/2\),
the existing source clover variables. Exact weighted variance gives
\[
 E\sum_iq_i^2c_i-B\sinh^2\omega
 =(1+w/2)\sum_{i<j}q_i^2q_j^2(c_i-c_j)^2\ge0.
\]
Since \(1-x^2=(\sum_iq_i^2c_i)/\sinh^2E_{\rm f}\) and
\(C=B\sinh\omega/\sinh E_{\rm f}\), this implies
\(C^2\le EB(1-x^2)\). The arithmetic-geometric mean inequality then yields
\[
 E(1-f\sigma x)+B(1+f\sigma x)+2fgC\ge0
\]
for each of the four orientations and either temporal spin, exactly the
complete full-current weight used above.

Only modes with \(x>0\) can oppose (17), since \(a,E,B,u_{\rm o}\) are nonnegative. Such a mode satisfies
\[
A>\cosh E_{\rm f}\ge5/4,\quad w>3/4,\quad \omega>1.
\]
On the complete spatial cube one has
\[
A\ge1/2,\quad e^{E_{\rm f}}<9,\quad e^\omega<14,\quad
E\le96,\quad B\le24.
\]
For example
\(\cosh E_{\rm f}\le A/2+2/A\le17/4\) for \(1/2\le A\le13/2\).
Each centered multiplier has magnitude below \(63\).
On the \(x>0\) subset the non-\(N^{-3}\) part of (9) is at most one.
Every one of its four thermal weights is at most \(2^{-t}e^{-t}\).
There are at most \(N^3\) modes. Therefore the complete positive contribution
to either \(L_E\) or \(L_B\) is at most
\[
4\cdot63\cdot96\,2^{-t}e^{-t}
=24192\,2^{-t}e^{-N/3}
\le\frac1{20}N^{-4}2^{-t}.
\tag{20}
\]
The last bound holds at \(N=96\), by the explicitly checked positive Taylor
lower bound for \(e^{32}\), and continues to hold because
\(N^4e^{-N/3}\) decreases for \(N\ge96\).
No small-field restriction or low-mode omission is used here.

Combining (17) and (20), and retaining the favorable electric zero mode, gives
\[
L_E,L_B\le-\frac15N^{-4}2^{-t}.
\tag{21}
\]
Equations (13), (18), and (21) prove (6).

## 4. A uniform relative matrix margin

For completeness a conservative upper bound makes the comparison tolerance
fully explicit. For every nonzero centered integer momentum \(n\), let
\(r=|n|\). On the full cube,
\[
w\ge\frac{8r^2}{N^2},\qquad
\sqrt w<\frac{5r}{N},\qquad
\omega=2\operatorname{arsinh}\sqrt{w/2}\ge\sqrt{w/2},
\]
where the last inequality follows by integrating
\((1+s^2)^{-1/2}\ge1/2\) on \(0\le s\le\sqrt3\).
Thus \(N\omega\ge2r\), \(1-e^{-N\omega}>1/2\), and
\(t\omega\ge2r/3\).

Using \(E\le16w\), \(B\le4w\),
\(C\le(16/3)w\sinh\omega\), the absolute full numerator of a mode is at most
\(40w+(32/3)w\sinh\omega\). After division by \(4A\sinh\omega\),
this is at most \(29\sqrt w\). Including the photon thermal divisor and
four orientations, the contribution to either full norm is bounded by
\[
1160\,r e^{-2r/3}N^{-4}2^{-t}.
\]
The same bound dominates the absolute mixed numerator. The shell with
\(q=\max_i|n_i|\ge1\) has at most \(26q^2\) lattice points,
\(q\le r<2q\), and \(e^{-2/3}<3/5\). Hence the total mode bound is
\[
60320\sum_{q\ge1}q^3(3/5)^q
=60320\cdot\frac{705}{8}
=5315700.
\]
Including the zero mode and the multiplier bound \(63\) proves
\[
p_\sigma\le6000000\,N^{-4}2^{-t},\qquad
|\partial p_\sigma|,\ |\partial Q_\sigma|
\le340000000\,N^{-4}2^{-t}.
\tag{22}
\]

The unnormalized two-row derivative matrix has determinant \(P/2\) and
Frobenius norm at most \(680000000\,N^{-4}2^{-t}\).
Its smaller singular value is at least the determinant magnitude divided by
the Frobenius norm. Dividing its rows by \(p_+,p_-\) decreases this lower
bound by at most their maximum. From (6) and (22),
\[
\sigma_{\min}\big(\text{matrix (3)}\big)
\ge
\frac{2/25}{680000000\cdot6000000}
>
\frac{1}{60000000000000000}.
\tag{23}
\]
The bound is deliberately conservative and independent of cutoff.

## 5. All remaining finite periods, with rational endpoints

[verify_wide_negative_thermal.py](verify_wide_negative_thermal.py) evaluates the complete pinned Fourier formula at every
\(N\in\{36,39,\ldots,93\}\), with no truncation of spatial modes, thermal
orientations or source rows. It proves (5) using exact outward intervals
whose endpoints are dyadic rationals.

The program uses Machin's formula for \(\pi\), alternating arctangent and
sine series with their signed remainder, integer square roots with explicit
outward rounding, and integer powers for every thermal exponential.
No floating point library or sampled background is used. Cartesian
permutation and sign multiplicities, including a single Nyquist sign for
even \(N\), reproduce every spatial momentum exactly once.
The same program checks every numerical inequality needed for (16),
(20) and (23) with rational Taylor bounds and exact fractions.

This is an analytic all-\(N\) theorem plus a finite exact prefix certificate,
not a claim about an interacting Haar integral.

## 6. The exact comparison that remains to be proved on the original law

The actual finite-cutoff common interval is available from inherited
theorems. Keep the same coupling \(g_N^2=1/\log N\), the same complete
unfluxed theta-zero Wilson–Majorana law, and the already proved upper endpoint
\[
m_N^+=1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3}.
\]
Pair the proposed lower mass with this endpoint on
\[
\boxed{[-1/2,m_N^+].}
\]
The [complete positive-endpoint proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/mass/complete_heavy_mass_polynomial_margin.md),
equations (4), (15), and (19), is independent of the chosen lower endpoint.
Its strict original numerator and Ward-determinant margins therefore apply
unchanged at this same \(m_N^+\). This reapplication receives no additional
positive-side credit.

Every mass of this interval is greater than minus one. The
[original signed partition theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/normalization/explicit_signed_partition_floor.md),
equations (1)–(2), gives at every admitted period, with either parity and
the original antiperiodic temporal seam,
\[
\boxed{
 Z_N(m,4\log N)
 \ge
 \left[\frac{2^{-6}}{576^4e^3(4\log N)^6}\right]^{N^4}
 >
 \left(\frac{1}{2^{63}N^6}\right)^{N^4}>0,
 \qquad -\frac12\le m\le m_N^+.
}
\]
The second inequality uses \(576<2^{10}\), \(e^3<2^5\),
\(\log N<N\), and \(6+40+5+12=63\).
This is the original integrated signed comparison, not a restriction to
positive background Pfaffians.

The complete source minors are polynomials in \(m\). Dividing by this
strictly positive original partition makes all finite normalized source
functions real analytic throughout the interval, with finite derivatives
at each fixed cutoff. More explicitly, the inherited
[complete source bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md),
equations (9)–(11), includes every degree through full saturation. For a
bounded original gauge spectator \(O\) and \(2k\) mass-independent source
rows \(F_j\), \(0\le k\le6N^4\), its specialization gives
\[
\left|
\left\langle O\prod_{j=1}^{2k}(F_j\lambda)\right\rangle_m
\right|
\le
2^k15^{6N^4-k}\,
\sup_U\left[|O(U)|\prod_{j=1}^{2k}\|F_j(U)\|_2\right].
\]
Indeed the original factor
\((m+8)^{6N^4-k}/(1+m)^{6N^4}\) decreases for \(m>-1\);
its value at \(-1/2\) is exactly \(2^k15^{6N^4-k}\).
Finite sums retain the original composite-source coefficients and contacts.
This is a finite-cutoff source bound with its displayed volume growth,
not cutoff-uniform critical-source control.

These observations verify the availability of this **candidate paired
auxiliary interval** under the same existing coupling constraint. They do
not modify the frozen manifest, enlarge the final required critical-mass
cap, or establish a new negative sign. The unresolved input is the actual
signed comparison at its lower endpoint.


At \(m=-1/2,\ \beta_N=4\log N\), form matrix (3) from the **actual**
original signed gauge/Majorana expectation, using its original full
electric and magnetic currents, centered differences, antiperiodic
boundary condition and physical zero-momentum source. In this paragraph
the actual \(p_\sigma\) are their complete positive reflected norms,
and the original signed vacuum is \(Z_N\). Restoring the physical source
unit consistently in the rows leaves (3) unchanged.

If both actual reflected norms are positive and the operator norm of the
difference between this actual matrix and the free matrix (3) is strictly
less than
\[
\frac{1}{60000000000000000},
\tag{24}
\]
then the straight segment between the matrices is invertible by (4).
Its determinant keeps the free negative sign. The exact original
two-history identity therefore gives
\[
\frac{P_{\rm actual}}
 {2 Z_N^2p_{+,{\rm actual}}p_{-,{\rm actual}}}
 =\det\begin{pmatrix}
 \partial p_{+,{\rm actual}}/p_{+,{\rm actual}}&
 \partial Q_{+,{\rm actual}}/p_{+,{\rm actual}}\\
 \partial p_{-,{\rm actual}}/p_{-,{\rm actual}}&
 \partial Q_{-,{\rm actual}}/p_{-,{\rm actual}}
 \end{pmatrix}<0.
\tag{25}
\]
The products still contain two independent integrated histories.

The actual bound (24) is unproved. Its statement retains the entire
interacting law: in particular four-gluino force terms and all contact
terms are part of the original actual identities, not omitted errors.
The tolerance does not assert that these terms are small. With the common
auxiliary interval and coupling verified above, a proof of (24), or a
sharper directly signed comparison at the same lower side, remains the
missing actual sign input before B08.3.3 could be considered. Determinant
regularity at a root, actual mass tuning, compatibility of the all-depth
trajectory and the original final mass cap remain separate outstanding
requirements.

No score or milestone status changes are requested by this comparator theorem.

