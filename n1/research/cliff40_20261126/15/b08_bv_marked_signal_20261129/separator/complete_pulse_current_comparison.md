# An original-source obstruction to conditional current normalization

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/current_margin_audit`. Input: PR #232,
`836b6f54e8a21c5478d0f681924a3e88bb29420b`, tree
`ed039a5f4a882427ef795901318e3c2a57ae36ca`.

**Proved below.** For every admitted period and every mass in the
prescribed window, an explicitly specified original gauge field has
zero complete conditional current, while its first complete electric
response and its first full-minus-character error remain strictly negative after
**all** selected temporal-link center signs and the original two-slice
pairing are performed. The complete charged fermion Pfaffian is strictly
positive at this field. The resulting obstruction concerns a uniform
conditional relative-current estimate. It does not exclude an estimate
after the remaining Haar integration, whose actual current is positive.

The author derived the pulse configuration, its complete source
contractions, the all-period tail comparison, and the paired signed
error. `/root` required retention of the reflected Wilson factor,
checked the full two-image free temporal trace, and emphasized the
distinction between the conditional zero and the actual integrated
current. Independent final-byte AI review is recorded separately.

## 1. Exact inputs and an original link configuration

Throughout retain

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad \beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The original current, clovers, measure, and readouts are exactly
[the current convention](inputs/current_and_ward.md), equations
(2), (4), (5), (13), and
[the original condition](inputs/original_condition.md), sections 1--2.
The hatted functions of \(U,m\) below are their full unweighted Berezin
polynomials. In particular

\[
\widehat\tau_i(U,m)=\ell_i\!\left(
\int d_C\lambda\,e^{-\lambda^TCD_W(m)\lambda/2}
\sum_{\vec x}\frac{T_0(t+1,\vec x)-T_0(t-1,\vec x)}2\,
\chi(0)^T\right),
\quad i=1,2.
\tag{2}
\]

There is no extra spatial averaging factor in (2).
\(\ell_1=\operatorname{tr}(C\,\cdot)\),
\(\ell_2=\operatorname{tr}(C\gamma_0\,\cdot)\),
\(T_0=\gamma_0\chi^E\), and the probe is the full
\(\chi=\chi^E+\chi^B\). The original force, Wilson defect, and
source contacts have not been substituted for this source.

Set every original temporal link to \(I_2\). For every spatial site,
set the direction-one links on exactly slices \(1,t+2\) to

\[
U_{(1,\vec x),1}=U_{(t+2,\vec x),1}
=\begin{pmatrix}
 (16N+i)/(16N-i)&0\\0&(16N-i)/(16N+i)
\end{pmatrix}.
\tag{3}
\]

Every other original spatial link is \(I_2\). Formula (3) evaluates
the complete original source on an allowed field; the gauge integral
is still over all original links. The real and imaginary parts of the
upper diagonal entry are

\[
\frac{256N^2-1}{256N^2+1},\qquad
\frac{32N}{256N^2+1}.
\tag{4}
\]

The four clover paths of the original definition, with
\(T_3=-i\sigma_3/2\), give

\[
F_{01}^{\,3}(0)=F_{01}^{\,3}(t+1)
=-\frac{32N}{256N^2+1},\qquad F_{01}(t-1)=0.
\tag{5}
\]

Every magnetic clover is zero at this field. Both clover pairs based
at slice \(t\) are also zero. These statements are evaluations of all
four leaves, not deletions from their definition. A selected temporal
link sign multiplies each affected plaquette by a scalar sign. A
plaquette equal to \(I_2\) or \(-I_2\) still has zero anti-Hermitian
part. Consequently

\[
\boxed{\widehat c_1(\varepsilon U,m)
=\widehat c_2(\varepsilon U,m)=0}
\tag{6}
\]

for **every** assignment of the selected center signs. The same is
true after negating every spatial link on slices \(t-1,t+1\), the
exact two-slice change in
[the inherited pairing](inputs/complete_electric_center_pairing.md),
equation (2). Evaluation bars below denote this link change, not a
second physical history. The inequalities \(t\ge12\) and
\(N-t\ge24\) keep both pulses and the probe and centered sink cuts
disjoint as used above. Equations (5)--(6) hold for odd and even
admitted periods.

## 2. The complete Pfaffian is positive throughout the mass window

At identity links the full free Wilson matrix at a momentum \(p\) is

\[
D_{\mathrm{free}}(m;p)
=m+\sum_{\mu=0}^3(1-\cos p_\mu)
 +i\sum_{\mu=0}^3\gamma_\mu\sin p_\mu,
\qquad p_0=(2k+1)\pi/N.
\tag{7}
\]

Its singular value is the square root of the squared real coefficient
plus \(\sum_\mu\sin^2p_\mu\). If \(\sin p_0\ne0\), then
\(\lvert\sin p_0\rvert\ge\sin(\pi/N)\ge2/N\).
If an odd period admits \(p_0=\pi\), its real coefficient is at
least \(2-1/2592>1\). Thus the full free matrix, with all spatial
momenta and all original spinor and color entries, has smallest
singular value at least \(2/N\).

Connect identity links to (3) by replacing \(i\) in its upper
diagonal fraction by \(i\rho\), \(0\le\rho\le1\), and using the
conjugate fraction in the other entry. The link angle is
\(2\arctan(\rho/(16N))<\rho/(8N)\) for \(\rho>0\).
For an adjoint link the operator norm of its difference from identity
is twice the absolute sine of this angle, less than \(\rho/(4N)\).
Only the two direction-one Wilson hopping terms change. Their
coefficients \((1\mp\gamma_1)/2\) each have norm one. Therefore

\[
\|D_W(m)-D_{\mathrm{free}}(m)\|<\frac1{2N},
\qquad \sigma_{\min}(D_W(m))>\frac3{2N}>0.
\tag{8}
\]

The same bound holds along the entire link path. The complete
Pfaffian is real by the full-spinor conjugation argument in
[pointwise reality](inputs/pointwise_reality_and_history_pairing.md),
section 1, applied also to the vacuum polynomial. At free links it
is positive: increase the mass continuously to a large positive mass;
there is no zero on that path by (7), and the leading oriented
coefficient of \(\operatorname{Pf}(CD_W)/\operatorname{Pf}(C)\)
is positive. Continuity along (8) proves

\[
\boxed{\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}>0.}
\tag{9}
\]

All charged color contributions remain in (9). The inverse below is
used only to evaluate the complete polynomial at this explicitly
nonsingular field. The globally defined source is still its original
Pfaffian polynomial, including its values on singular charts.

## 3. Complete spinor traces and both thermal images

At (3), adjoint color three is neutral, so its exact propagator equals
the corresponding free propagator (7). The other two colors remain
in the full factor (9). The curvature in (5) couples the source to
this neutral entry by its actual value. The Gaussian covariance is
\(D_W^{-1}C^{-1}\) with the original orientation.

The Clifford relation
\(C^{-1}(\gamma_0\gamma_1)^TC=-\gamma_0\gamma_1\)
gives the two complete readouts of the nonzero centered sink:

\[
\begin{aligned}
\operatorname{tr}\!\left[
C\gamma_1D_{\mathrm{free}}^{-1}C^{-1}
(\gamma_0\gamma_1)^T\right]
&=-\operatorname{tr}(\gamma_0D_{\mathrm{free}}^{-1}),\\
\operatorname{tr}\!\left[
C\gamma_0\gamma_1D_{\mathrm{free}}^{-1}C^{-1}
(\gamma_0\gamma_1)^T\right]
&=\operatorname{tr}(D_{\mathrm{free}}^{-1}).
\end{aligned}
\tag{10}
\]

All four output spinor positions are traced. The factor \(1/2\)
from the centered difference remains in the formulas below.

For stating the full temporal trace, the original free dispersion
has spatial coefficient \(1+m+\sum_i(1-\cos p_i)\); its positive
energy \(E_p\) is specified by

\[
\cosh E_p=
\frac{[1+m+\sum_i(1-\cos p_i)]^2+1+\sum_i\sin^2p_i}
{2[1+m+\sum_i(1-\cos p_i)]}.
\tag{11}
\]

Summing all antiperiodic temporal momenta in (7) gives

\[
\boxed{\operatorname{tr}\bigl[
\gamma_0D_{\mathrm{free}}^{-1}(t+1,p)\bigr]
=\frac{2}{1+m+\sum_i(1-\cos p_i)}
\frac{e^{-E_p(t+1)}+e^{-E_p(N-t-1)}}{1+e^{-E_pN}}>0.}
\tag{12}
\]

For nonzero \(E_p\) the other complete trace is

\[
\operatorname{tr}D_{\mathrm{free}}^{-1}(t+1,p)
=\frac{2[1+m+\sum_i(1-\cos p_i)-\cosh E_p]}
{[1+m+\sum_i(1-\cos p_i)]\sinh E_p}
\frac{e^{-E_p(t+1)}-e^{-E_p(N-t-1)}}{1+e^{-E_pN}}.
\tag{13}
\]

Both temporal arcs are present. At spatial momentum zero these are
the following expressions valid also at \(m=0\):

\[
\begin{aligned}
\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}(t+1,0)]
&=\frac{2[(1+m)^{N-t-2}+(1+m)^t]}{1+(1+m)^N},\\
\operatorname{tr}D_{\mathrm{free}}^{-1}(t+1,0)
&=\frac{2[(1+m)^{N-t-2}-(1+m)^t]}{1+(1+m)^N}.
\end{aligned}
\tag{14}
\]

In particular, the two traces at \(m=0,p=0\) are exactly \(2,0\).
At spatial momentum \((2\pi/3,2\pi/3,2\pi/3)\), allowed because
\(3\mid N\), the coefficient in (11)--(13) is \(11/2+m\) and

\[
\cosh E_{(2\pi/3,2\pi/3,2\pi/3)}
=\frac{(11/2+m)^2+13/4}{2(11/2+m)}.
\tag{15}
\]

The exact inequalities
\(e^{-E_0}=\min(1+m,(1+m)^{-1})>1/2\),
\(1+m<2\), \(11/2+m>5\), and
\(e^{-E_{(2\pi/3,2\pi/3,2\pi/3)}}<(11/2+m)^{-1}<1/5\)
imply, since \(t+1\le N/2\),

\[
\begin{aligned}
\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}(t+1,0)]
&>2^{-t-2},\\
0<\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}
(t+1,(2\pi/3,2\pi/3,2\pi/3))]
&<\frac45\,5^{-t-1}\\
&<\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}(t+1,0)].
\end{aligned}
\tag{16}
\]

The last comparison uses \((8/5)(2/5)^{t+1}<1\).
No spatial Fourier coefficient of the original source is dropped:
the following spatial profile has exactly the displayed Fourier
support when the complete spatial sum is performed.

## 4. All selected center signs, with the actual source coefficients

Use exactly the selected temporal links with
\(x_1+x_2+x_3=0\pmod3\). There are \(N^4/3\), no plaquette
contains two, and each has its original six incident plaquettes.
The notation \(\langle\cdot\rangle_\varepsilon\) is the normalized
sum over **all** those signs. It includes the source-invariant signs
already integrated in
[the parent averaging](inputs/complete_vacuum_mean_integration.md).
The remaining dependence on the original links is retained.

At each nontrivial temporal cut \(0,1,t+1,t+2\), a selected star
has two plaquettes with the value (4) and four with value one.
For any one of these stars its two original factors are exactly

\[
\begin{aligned}
w_e(1)&=\exp\!\left[-\frac{4\beta_N}{256N^2+1}\right],\\
w_e(-1)&=\exp\!\left[-\beta_N
 \left(10+2\frac{256N^2-1}{256N^2+1}\right)\right],\\
\frac{w_e(1)-w_e(-1)}{w_e(1)+w_e(-1)}
&=\tanh\!\left[\beta_N
 \left(4+2\frac{256N^2-1}{256N^2+1}\right)\right]
\in(1/2,1).
\end{aligned}
\tag{17}
\]

The probe at the spatial origin has the same selected temporal edge
in its two nonzero future leaves. Its mean curvature therefore
acquires the last ratio in (17). At the nonzero sink \(t+1\), the
two future leaves have the following complete means:

| Spatial coordinate sum modulo three | Mean multiplying the curvature in (5) |
|---|---|
| 0 | \((w_e(1)-w_e(-1))/(w_e(1)+w_e(-1))\) |
| 1 | \(w_e(1)/(w_e(1)+w_e(-1))\) |
| 2 | \(w_e(1)/(w_e(1)+w_e(-1))\) |

The probe and sink stars are disjoint. The profile in this table is
exactly

\[
\frac{1+2\frac{w_e(1)-w_e(-1)}{w_e(1)+w_e(-1)}}3
+\frac{\frac{w_e(1)-w_e(-1)}{w_e(1)+w_e(-1)}-1}3
\cos\!\left[\frac{2\pi}3(x_1+x_2+x_3)\right].
\tag{18}
\]

The \(N^{-3}\) in the spatial Fourier propagator cancels the
complete spatial sum. Equations (5), (10), and (18) yield **both**
original conditional electric responses:

\[
\begin{aligned}
\left\langle w
\begin{pmatrix}\widehat\tau_1\\\widehat\tau_2\end{pmatrix}
\right\rangle_\varepsilon
={}&\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}
\frac1{6}\left(\frac{32N}{256N^2+1}\right)^2
\langle w\rangle_\varepsilon
\frac{w_e(1)-w_e(-1)}{w_e(1)+w_e(-1)}\\
&\times\Bigg[
\left(1+2\frac{w_e(1)-w_e(-1)}{w_e(1)+w_e(-1)}\right)
\begin{pmatrix}
-\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}(t+1,0)]\\
\operatorname{tr}D_{\mathrm{free}}^{-1}(t+1,0)
\end{pmatrix}\\
&\qquad+
\left(\frac{w_e(1)-w_e(-1)}{w_e(1)+w_e(-1)}-1\right)
\begin{pmatrix}
-\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}
(t+1,(2\pi/3,2\pi/3,2\pi/3))]\\
\operatorname{tr}D_{\mathrm{free}}^{-1}
(t+1,(2\pi/3,2\pi/3,2\pi/3))
\end{pmatrix}\Bigg].
\end{aligned}
\tag{19}
\]

Thus the first entry is strictly negative by (9), (16), and (17).
The second entry is evaluated by the same complete formula; no sign
for it is needed or asserted. At these fields \(S_0=-T_0\) at both
centered sink slices, so the complete conditional \(s_i\) are
\(-\tau_i\). Together with (6), this evaluates all six readouts on
this orbit. It is not an evaluation of their integrated products.

## 5. The two-slice pairing retains the reflected Wilson weight

The two-slice change flips every plaquette in cuts
\(t-2,t-1,t,t+1\). Each selected star on these cuts is wholly
flipped, so its even mean stays fixed and its odd mean changes sign.
Exactly \(N^3/3\) flipped unselected plaquettes have the value (4),
and exactly \(11N^3/3\) have value one. Consequently

\[
\boxed{
\frac{\left.\langle w\rangle_\varepsilon\right|_{\mathrm{pair}}}
{\langle w\rangle_\varepsilon}
=\exp\!\left[-\frac{2\beta_NN^3}3
 \left(11+\frac{256N^2-1}{256N^2+1}\right)\right]>0.}
\tag{20}
\]

Here an evaluation bar with `pair` means the changed field, whereas
\(\langle\cdot\rangle_{\varepsilon,\mathrm{pair}}\) below is the
arithmetic mean of the original and changed complete amplitudes.
The reflected factor (20) is never removed.

Both original electric source polynomials reverse sign, the full
Pfaffian is unchanged, and the probe star is unchanged. The reflected
version of (19) therefore has the same positive factor outside its
brackets, with \(\langle w\rangle_\varepsilon\) replaced by its
changed value, and bracket coefficients

\[
2\frac{w_e(1)-w_e(-1)}{w_e(1)+w_e(-1)}-1,
\qquad
\frac{w_e(1)-w_e(-1)}{w_e(1)+w_e(-1)}+1.
\tag{21}
\]

The two trace columns retain precisely the signs in (19).
In particular both contributions to the paired first response are
negative, and

\[
\boxed{
\langle w\widehat\tau_1\rangle_{
\varepsilon,\mathrm{pair}}<0,
\qquad
\langle w\widehat c_i\rangle_{
\varepsilon,\mathrm{pair}}=0\quad(i=1,2).}
\tag{22}
\]

This is the exact residual signed correlation after the Wilson
hyperbolic-sine pairing. The unselected Wilson factors in (20),
including their very different magnitudes, stay inside it.

For completeness the full original sign-averaged weight in (19) is

\[
\begin{aligned}
\langle w\rangle_\varepsilon
={}&\exp\!\left[-\frac{2\beta_N}{256N^2+1}\frac{4N^3}3\right]
\left[\frac{w_e(1)+w_e(-1)}2\right]^{4N^3/3}
\left[\frac{1+N^{-48}}2\right]^{N^4/3-4N^3/3}.
\end{aligned}
\tag{23}
\]

There are \(4N^3/3\) unselected plaquettes with value (4) and
\(4N^4-4N^3/3\) unselected plaquettes with value one. All are
included in (23); the latter have full weight one but nontrivial
finite character weight below.

## 6. A signed omitted tail at this original pulse, for every period

The inherited one-plaquette coefficients and its exact tail satisfy

\[
q_{N,J}=\sum_{n=J+2}^{\infty}
\frac{2n^2N^{-4}I_n(\beta_N)}{\beta_N},
\qquad N^{-276}<q_{N,J}<N^{-128}.
\tag{24}
\]

The upper bound and positive finite kernels are in
[the inherited finite-character proof](inputs/finite_character_positive_weight.md),
sections 1 and 3; the lower bound is
[the original margin obstruction](inputs/old_current_margin_obstruction.md),
equation (14). In particular \(k_J(1)=1-q_{N,J}\) and
\(\lvert e^{-\beta_N(1-x)}-k_J(x)\rvert\le q_{N,J}\).

The first omitted normalized character, at (4), is

\[
\frac{\sin[(J+2)2\arctan(1/(16N))]}
{(J+2)\sin[2\arctan(1/(16N))]}>\frac56.
\tag{25}
\]

Indeed \(\log N<N/9\) for \(N\ge36\): at 36 the inequality
follows from \(e^4>\sum_{k=0}^5 4^k/k!=643/15>36\), and the
derivative of \(N/9-\log N\) is positive thereafter. Thus

\[
(J+2)2\arctan(1/(16N))
<\frac{64\log N+1}{8N}
<\frac89+\frac1{8N}\le\frac{257}{288}<1.
\tag{26}
\]

Use \(\sin y>y-y^3/6\) for \(0<y<1\) in the numerator of
(25), and \(\sin y<y\) in its denominator.

From the positive series for \(I_n\),
\(I_{n+1}(\beta_N)/I_n(\beta_N)<\beta_N/[2(n+1)]\).
For every \(n\ge J+2\ge16\beta_N\), the ratio of successive
omitted coefficient masses is therefore less than

\[
\frac{\beta_N(n+1)}{2n^2}
\le\frac1{32}\left(1+\frac1n\right)<\frac1{16}.
\tag{27}
\]

Their sum after the first is less than one fifteenth of the first.
Every other normalized character has absolute value at most one.
Equations (25)--(27) give the explicit signed bound

\[
\boxed{
e^{-2\beta_N/(256N^2+1)}
-k_J\!\left(\frac{256N^2-1}{256N^2+1}\right)
>\left(\frac56-\frac1{15}\right)\frac{15}{16}q_{N,J}
=\frac{23}{32}q_{N,J}>0.}
\tag{28}
\]

At the negative of (4), the first omitted character has sign
\((-1)^{J+1}\). Multiplication by this sign gives the same
strict lower bound \(23q_{N,J}/32\) for the tail there. Thus (28)
and its negative-argument counterpart cover both cutoff parities;
no sign of the finite star's normalized odd/even ratio is inferred
from them.

## 7. Both complete star means decrease

The finite six-plaquette factors at a nontrivial cut are

\[
\begin{aligned}
w_{J,e}(1)&=
k_J\!\left(\frac{256N^2-1}{256N^2+1}\right)^2 k_J(1)^4,\\
w_{J,e}(-1)&=
k_J\!\left(-\frac{256N^2-1}{256N^2+1}\right)^2 k_J(-1)^4.
\end{aligned}
\tag{29}
\]

Since \(8\log N/(256N^2+1)<1/(288N)<1/4\),
the full one-plaquette factor at (4) exceeds \(3/4\), and its
finite value exceeds \(1/2\). Equations (24), (28), and
\(1-(1-q)^4\ge q\) for \(0<q<1\) imply

\[
w_e(1)-w_{J,e}(1)>\frac14q_{N,J}.
\tag{30}
\]

Each negative-argument full factor is at least \(N^{-8}\).
Its relative error is at most \(N^8q_{N,J}<1/16\).
The exact inequality
\((1+u)^6-1<12u\) for \(0<u<1/16\) follows from
\(6(17/16)^5<12\). Moreover
\(w_e(-1)<4N^{-48}\). Thus

\[
\left|w_{J,e}(-1)-w_e(-1)\right|
<48N^{-40}q_{N,J}<\frac18q_{N,J}.
\tag{31}
\]

Combining (30)--(31) proves **both** inequalities

\[
\boxed{
\frac{w_e(1)\mathbin{\pm}w_e(-1)}2
-\frac{w_{J,e}(1)\mathbin{\pm}w_{J,e}(-1)}2
>\frac1{16}q_{N,J}>0.}
\tag{32}
\]

An all-identity star obeys the same strict monotonicity: its plus
factor changes from one to \((1-q_{N,J})^6\), while the absolute
change of its minus factor \(N^{-48}\) is less than
\(12N^{-40}q_{N,J}<q_{N,J}/2\).

The finite odd means themselves are positive. More explicitly, (4)
exceeds \(3/4\), so
\(k_J(-x_p)<2N^{-7}\), \(k_J(-1)<2N^{-8}\), whereas
\(k_J(x_p)>1/2\), \(k_J(1)>1/2\). Hence

\[
\frac{w_{J,e}(-1)}{w_{J,e}(1)}
<4096N^{-46}<N^{-40}<\frac13,
\qquad
\frac{w_{J,e}(1)-w_{J,e}(-1)}
{w_{J,e}(1)+w_{J,e}(-1)}\in(1/2,1).
\tag{33}
\]

The finite normalized odd/even ratio need not be smaller than the
full ratio. The argument uses (32), which compares their numerator
and denominator means separately.

## 8. The full paired marked error has a certified nonzero sign

The exact finite source amplitude is (19), with each full scalar
weight replaced by its finite counterpart (29), and the same full
Pfaffian and propagator traces. Its first entry is negative by
(16) and (33).

To compare its magnitude with the full entry, distribute the first
trace coefficient in (19) before taking absolute values. The two
coefficients of the positive first and second powers of the odd/even
ratio are respectively

\[
\begin{aligned}
&\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}(t+1,0)]
-\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}
(t+1,(2\pi/3,2\pi/3,2\pi/3))]>0,\\
&2\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}(t+1,0)]
+\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}
(t+1,(2\pi/3,2\pi/3,2\pi/3))]>0.
\end{aligned}
\tag{34}
\]

There are \(4N^3/3\ge2\) nontrivial even star means in (23).
Multiplying either ratio power by (23) leaves a positive product of
the even means and respectively one or two odd means: all powers
are nonnegative integers. Every such factor strictly decreases by
(32), including the all-identity even means. Every unselected
nontrivial plaquette decreases by (28). Each unselected identity
plaquette supplies the additional exact factor \(1-q_{N,J}\),
and there are \(4N^4-4N^3/3\ge1\) of them. Thus

\[
\boxed{
0<-\langle w_J\widehat\tau_1\rangle_\varepsilon
\le(1-q_{N,J})[-\langle w\widehat\tau_1\rangle_\varepsilon].}
\tag{35}
\]

This is a comparison of the complete actual source values. In
particular it does not replace their coefficients by an absolute
source budget. The same factorwise comparison proves
\(0<\langle w_J\rangle_\varepsilon<\langle w\rangle_\varepsilon\).

The exact finite reflected mean ratio, with every changed
unselected plaquette retained, is

\[
\frac{\left.\langle w_J\rangle_\varepsilon\right|_{\mathrm{pair}}}
{\langle w_J\rangle_\varepsilon}
=\left[
\frac{k_J(-(256N^2-1)/(256N^2+1))}
{k_J((256N^2-1)/(256N^2+1))}
\right]^{N^3/3}
\left[\frac{k_J(-1)}{k_J(1)}\right]^{11N^3/3}
<N^{-83N^3/3}<N^{-27N^3}.
\tag{36}
\]

Indeed the two ratios are less than \(4N^{-7}\le N^{-6}\)
and \(4N^{-8}\le N^{-7}\), respectively. Formula (20) also
is less than \(N^{-27N^3}\). These are bounds on retained terms,
not instructions to set them to zero.

By (16)--(19), the positive magnitude of the unreflected full first
response is greater than

\[
\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}
\left(\frac{32N}{256N^2+1}\right)^2
\langle w\rangle_\varepsilon
\frac{\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}(t+1,0)]}{8}.
\tag{37}
\]

The positive magnitude of the **reflected finite** first response is
less than the same displayed product with \(1/8\) replaced by
\(N^{-27N^3}/2\). This follows directly from (21), (33), (36),
and the upper comparison in (16). The reflected full first response
is negative, so retaining it can only improve the lower bound on the
full-minus-finite magnitude.

Finally \(N^{-27N^3}<q_{N,J}/8\), since (24) holds and
\(N^{27N^3-276}>8\) for \(N\ge36\). Equations (35)--(37),
including the factor \(1/2\) from the pairing, prove

\[
\boxed{\begin{aligned}
\left\langle(w-w_J)\widehat\tau_1\right\rangle_{
\varepsilon,\mathrm{pair}}
<-{}&\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}
\left(\frac{32N}{256N^2+1}\right)^2
\langle w\rangle_\varepsilon\\
&\times\operatorname{tr}[\gamma_0D_{\mathrm{free}}^{-1}(t+1,0)]
\frac{q_{N,J}}{32}<0.
\end{aligned}}
\tag{38}
\]

Every factor on the right is an explicitly identified positive
original quantity or an exactly bounded actual tail. The factor
\(1/32\) follows from
\(\tfrac12[q/8-N^{-27N^3}/2]>q/32\).
The entire mass window and every original admitted period are
covered. No numerical interacting gauge integral is used.

## 9. The paired conditional response takes both signs

Replace only the link matrix on slice \(t+2\) in (3) by its inverse.
Keep the original probe pulse on slice one. All scalar plaquette traces,
both full and finite star weights, (20), and (36) stay exactly the same.
The neutral free propagator stays the same. The full Wilson perturbation
bound (8) applies with either pulse sign, so the new **complete**
Pfaffian is again strictly positive.

The actual sink curvature at \(t+1\) reverses sign, while the probe
curvature does not. This holds for every selected sign assignment and
after the two-slice change. Therefore the complete paired two-response
vector, for either full or finite weight, reverses sign multiplied by
the positive ratio of the two complete Pfaffians. The full-minus-finite
error vector obeys the same exact relation. In particular (22) and
(38) have strictly positive counterparts at this second original field.

Any gauge-independent real linear combination that is nonzero on this
response vector consequently has opposite signs on these two fields,
even **after** all selected signs and the two-slice pairing are summed.
A combination annihilating this vector is not excluded by this argument.
It neither proves that every possible separator direction fails nor
excludes a positive integrated separating combination.

## 10. Precisely what conditional comparison fails

Equation (6) makes the paired conditional full-current amplitude
zero. It also makes every conditional second moment of the original
current zero on this complete sign orbit, for both full and finite
weights. Equation (38) makes the fully averaged and paired electric
error nonzero at the same field. Thus no finite constant, even one
depending on \(N,m\), bounds the square of that conditional
electric error pointwise by the square of the conditional full
current, or by its conditional squared-source moment.

This also excludes an almost-everywhere version of either uniform
conditional bound. The complete Pfaffian polynomials, the finite
sign sums, both weights, and their paired amplitudes are continuous
in the remaining original links. At (3) the numerator is strictly
nonzero and either proposed denominator is zero. For any proposed
finite constant a sufficiently small open neighborhood violates
the bound. Every such neighborhood has positive product Haar
measure. The argument does not rely on assigning positive measure
to the pulse family itself.

The actual integrated current is a different quantity:

\[
\widehat c_2(m)=Z_N(m)c_2(m)
=\int dU\,\langle w\widehat c_2\rangle_{
\varepsilon,\mathrm{pair}}>0.
\tag{39}
\]

Its strict positivity is inherited; (6) does not contradict (39).
An estimate after this remaining Haar integration can still control
the complete error at the signal (39). Neither (22) nor (38)
determines the sign of an integrated electric response: other
original fields remain in the integral. The physical numerator and
determinant still contain their two independent histories. The
pulse orbit and its auxiliary pairing are not identified with those
histories.

No signed physical numerator endpoint, determinant margin on its
possible-zero set, integrated electric separator, or original
small-ratio sequence is proved. Direct Ward, its contacts, all
singular-chart polynomials, the acceptance criterion, and the ledger
are unchanged. Reviewed score remains \(1011/25=40.44\).

## Verification scope

The accompanying exact verifier checks the complete four-leaf source
geometry, the selected signs and reflected unselected counts for
both parity classes of admitted periods, the full four-spinor
contractions, finite antiperiodic free-trace identities, and the
rational inequalities used in the all-period analytic proof.
Its receipt separates these finite method groups from the analytic
uniform conclusion. It evaluates no original interacting Haar
center, second moment, numerator, or determinant.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
