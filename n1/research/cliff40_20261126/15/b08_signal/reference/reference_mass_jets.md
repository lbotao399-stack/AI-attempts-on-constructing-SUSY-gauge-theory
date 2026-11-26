# Complete mass derivatives at the physical reference signal scale

26 November 2026, UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_reference_response`.
Issue149 / PR166, Wilson–Majorana B08. Inspected main:
`96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
Preceding published packet:
`13bd685f11823b3534cf227c9ef3a64328178e82`.

**Result.** Every mass derivative of the complete fixed-period compact
reference has an explicit summable bound at the original current and
determinant signal scales. The radius is \(1/(4N)\); the proof retains the
temporal contact terms that enter differentiated propagators. The
nearest complex mass poles of the individual reference currents can
also be computed exactly. They cancel in the full reference Ward ratio,
whose continuation there is exactly \(\pm i\sin(\pi/N)\).

These are reference theorems. They do not estimate the interacting
two-coarse source error, establish the original critical trajectory,
or close B08. The accepted Wilson score remains 40.

## 1. Original quantities and scope of the reference

Retain the full original \(\chi\), \(T_0\), \(S_0\), the two original
traces, all four spinor coordinates, all three colors, every clover
plane, every spatial momentum and both thermal images. Throughout the
mass-bound calculation use the existing domain

\[
3\mid N,\qquad N\ge9,\qquad t=N/3,\qquad |m|\le1/2592.
\tag{1}
\]

The original reference and determinant are

\[
(c_{i,0},\tau_{i,0},s_{i,0})
=\lim_{g\downarrow0}g^{-2}(c_i,\tau_i,s_i),\qquad
\delta_{N,0}=c_{1,0}\tau_{2,0}-c_{2,0}\tau_{1,0}.
\tag{2}
\]

Their complete compact identification is the prior
[PR81 theorem, §§1–3](sources/compact_ward_root.md).
In particular it is a limit at fixed \(N\). It is not the conditional
identity-coarse field integral. The imported
[compact residue calculation, §2](sources/compact_residue.md)
integrates the full flat-holonomy space: the central neighborhoods
supply the logarithmic residue, while smooth amplitudes that vanish at
the centers have no logarithmic enhancement. The constant-curvature
covariance \(1/N^4\) per plane survives in the residue. Bounds in this
comparison depend on the fixed period. Nothing in the imported
identification supplies the needed uniform interacting error along the
prescribed coupling sequence.

The preceding
[all-period determinant proof](sources/all_period_reference_determinant.md)
and
[complete signal-window estimate](sources/reference_signal_mass_window.md)
are used below. Their exact source bytes and immutable revisions are
recorded in `source_registry.json`.

For each of the two original traces, the new bounds are

\[
\boxed{
N^4\sum_{n=0}^{\infty}
\frac{|\partial_m^n c_{i,0}(m)|}{n!(4N)^n}
\le 4\cdot10^9
 e^{-N|\log(1+m)|/6}.}
\tag{3}
\]

For either original differentiated current, separately,

\[
\boxed{
N^5\sum_{n=0}^{\infty}
\frac{|\partial_m^n\tau_{i,0}(m)|}{n!(4N)^n},
\quad
N^5\sum_{n=0}^{\infty}
\frac{|\partial_m^n s_{i,0}(m)|}{n!(4N)^n}
\le 3\cdot10^{14}
 [1+N|\log(1+m)|]e^{-N|\log(1+m)|/6}.}
\tag{4}
\]

Both quantities before the inequality obey the stated right-hand side.
For the original signed determinant,

\[
\boxed{
N^9\sum_{n=0}^{\infty}
\frac{|\partial_m^n\delta_{N,0}(m)|}{n!(4N)^n}
\le3\cdot10^{24}
 [1+N|\log(1+m)|]e^{-N|\log(1+m)|/3}.}
\tag{5}
\]

In particular, each derivative separately is bounded by the right-hand
side multiplied by \(n!(4N)^n\) and the corresponding signal power.
On every fixed interval \(|m|\le M/N\), these are explicit uniform bounds
for the derivatives with respect to the existing scaled mass \(z=Nm\).
They do not establish a sign for the interacting physical slope.

## 2. Full four-spinor image estimate

Use the existing dispersion quantities

\[
w=\sum_{j=1}^3(1-\cos k_j),\qquad
S^2=\sum_{j=1}^3\sin^2k_j,\qquad b=1+m+w,
\]
\[
\cosh\omega_b=1+w,\qquad
\cosh\omega_f=\frac{b^2+1+S^2}{2b}.
\tag{6}
\]

The preceding signal-window proof establishes, on the whole grid and
the signed mass interval,

\[
b>1/2,\qquad
\omega_f\ge|\log(1+m)|,\qquad
\cosh\omega_f<8,\qquad
\sinh\omega_f\le27[|\log(1+m)|+\sinh\omega_b].
\tag{7}
\]

For \(1\le u\le N-1\), write the existing complete fermion images as

\[
U(u)=
\frac{e^{-u\omega_f}+e^{-(N-u)\omega_f}}
 {2b(1+e^{-N\omega_f})},
\qquad
H(u)=
\frac{e^{-u\omega_f}-e^{-(N-u)\omega_f}}
 {2b\sinh\omega_f(1+e^{-N\omega_f})},
\]
\[
Y(u,-\boldsymbol k)=
U(u)\gamma_0+
H(u)\left[(b-\cosh\omega_f)I+
 i\sum_{j=1}^3\gamma_j\sin k_j\right].
\tag{8}
\]

The antiperiodic continuation is \(Y(u+N)=-Y(u)\).
At the original coincident-time contact the exact formula is

\[
Y(0,-\boldsymbol k)=
\frac{I}{2b}
+H(0)\left[(b-\cosh\omega_f)I+
 i\sum_{j=1}^3\gamma_j\sin k_j\right].
\tag{9}
\]

The full Euclidean Clifford relation and the dispersion identity give

\[
\begin{aligned}
&\left[(b-\cosh\omega_f)I-
 i\sum_j\gamma_j\sin k_j\right]
 \left[(b-\cosh\omega_f)I+
 i\sum_j\gamma_j\sin k_j\right]\\
&\hspace{25mm}
=\left[(b-\cosh\omega_f)^2+S^2\right]I
=\sinh^2\omega_f\,I.
\end{aligned}
\tag{10}
\]

Consequently, with the operator norm on the complete four-spinor
space, (8) and (9) yield for every \(0\le u<N\)

\[
\boxed{\;
\|Y(u,-\boldsymbol k)\|
\le b^{-1}e^{-\omega_f\min(u,N-u)}
\le2e^{-\omega_f\min(u,N-u)}.
\;}
\tag{11}
\]

For (8), the sum and difference of the two positive images combine to
twice their maximum. For (9), the resulting bound is
\(1/[b(1+e^{-N\omega_f})]\le b^{-1}\).
At spatial zero and \(m=0\), the exact values are
\(Y(0)=I/2\) and \(Y(u)=\gamma_0/2\) for \(1\le u<N\).
Thus no division by \(\sinh0\) occurs. The three-color extension is
the identity in color and preserves this norm.

## 3. All mass derivatives, including temporal contacts

The original Wilson mass enters as \(D_W(m+\Delta m)=D_W(m)+\Delta m I\).
The coefficient of each mass derivative is therefore the exact finite
antiperiodic convolution

\[
\frac{\partial_m^nY(u)}{n!}
=(-1)^n
\sum_{u_1,\ldots,u_n=0}^{N-1}
Y(u-u_1)Y(u_1-u_2)\cdots Y(u_n).
\tag{12}
\]

For \(n=0\) the right side is \(Y(u)\).
All seam signs remain through the antiperiodic extension.
Multiply the norm at time \(u\) by
\(e^{\omega_f\min(u,N-u)/2}\).
The corresponding supremum of (11) is at most 2, and its sum over all
\(N\) times is at most \(2N\). The circular distance obeys its triangle
inequality, so a convolution has weighted supremum at most the
weighted supremum of one factor times the weighted sum of the other.
Applying this \(n\) times in (12) and summing the geometric series gives

\[
\boxed{
\sum_{n=0}^{\infty}
\frac{\|\partial_m^nY(u)\|}{n!(4N)^n}
\le4e^{-\omega_f\min(u,N-u)/2}.}
\tag{13}
\]

The time difference needs a separate calculation. At the separated
times \(2\le u\le N-2\), direct differentiation of both images gives

\[
\begin{aligned}
\partial_0^cY(u)
={}&-\sinh^2\omega_f H(u)\gamma_0\\
&-U(u)\left[(b-\cosh\omega_f)I+
 i\sum_j\gamma_j\sin k_j\right].
\end{aligned}
\tag{14}
\]

Extend the displayed separated-image expression to \(u=1,N-1\), and
give that expression value zero at \(u=0\). Its weighted supremum is
at most \(2\sinh\omega_f\).
The difference between the true \(\partial_0^cY\) and this expression
is supported exactly on the three temporal contact sites. Its values
are

\[
\begin{array}{c|c}
u & \text{contact contribution}\\ \hline
0 & U(1)\gamma_0\\[1mm]
1 & (\gamma_0-I)/(4b)\\[1mm]
N-1 & -(\gamma_0+I)/(4b).
\end{array}
\tag{15}
\]

They follow directly from (9) and antiperiodicity.
Their complete weighted sum is bounded by

\[
2e^{-\omega_f}+2e^{\omega_f/2}<10,
\tag{16}
\]

since \(\cosh\omega_f<8\) implies \(e^{\omega_f/2}<4\).

Apply the centered difference to the first factor of (12).
For the separated-image part, the complete series is bounded by
\(2\sinh\omega_f\sum_{n\ge0}2^{-n}=4\sinh\omega_f\).
At a separated time the undifferentiated contact contribution vanishes,
but every positive mass order retains it. The corresponding full bound
is

\[
\sum_{n=1}^{\infty}
\frac{10\cdot2(2N)^{n-1}}{(4N)^n}
=\frac{10}{N}.
\tag{17}
\]

Thus, for \(2\le u\le N-2\),

\[
\boxed{
\sum_{n=0}^{\infty}
\frac{\|\partial_m^n\partial_0^cY(u)\|}{n!(4N)^n}
\le\left(4\sinh\omega_f+\frac{10}{N}\right)
e^{-\omega_f\min(u,N-u)/2}.}
\tag{18}
\]

Discarding the original contacts before applying mass derivatives
would miss the \(10/N\) term. They are part of the estimate even though
the measured time itself lies outside their support.

## 4. Full current contractions and every spatial momentum

The existing complete curvature matrix \(X(u,\boldsymbol k)\) acts
on all six clover planes and already includes the three-color trace.
Its exact pole images, with both periodic images retained, give for
nonzero spatial momentum and the required separated times

\[
\|X(t,\boldsymbol k)\|\le36\sinh\omega_b\,e^{-t\omega_b},
\qquad
\|\partial_0^cX(t,\boldsymbol k)\|
\le36\sinh^2\omega_b\,e^{-t\omega_b}.
\tag{19}
\]

The second bound follows by taking the centered difference of each
complete pole image; it is not a derivative of an inequality.
The electric clover polynomial contact is supported at distances at
most one. All of \(t,t-1,t+1\) are outside that support under (1).

Since \(\cosh\omega_b\le7\), the average of the adjacent curvature
matrices has norm at most

\[
252\sinh\omega_b\,e^{-t\omega_b}.
\tag{20}
\]

Equation (13), with \(e^{\omega_f/2}<4\), bounds the complete Taylor sum
of the adjacent average of \(Y\) by \(16e^{-t\omega_f/2}\).
The centered discrete product rule is exactly

\[
\partial_0^c(XY)(t)
=\partial_0^cX(t)\frac{Y(t+1)+Y(t-1)}2
+\frac{X(t+1)+X(t-1)}2\partial_0^cY(t).
\tag{21}
\]

Each of the 36 plane pairs costs at most four times the fermion
operator norm in either original trace. All current gamma matrices
and both trace matrices have norm one. Equations (13), (18)–(21)
therefore give the undifferentiated nonzero-spatial contribution

\[
\frac{20736}{N^3}
\sum_{\boldsymbol k\ne0}\sinh\omega_b\,
e^{-t(\omega_b+\omega_f/2)}
\tag{22}
\]

to the Taylor sum in (3), and give either differentiated current the
complete bound

\[
\frac1{N^3}\sum_{\boldsymbol k\ne0}
\left[
82944\sinh^2\omega_b
+145152\sinh\omega_b\sinh\omega_f
+\frac{362880}{N}\sinh\omega_b
\right]e^{-t(\omega_b+\omega_f/2)}.
\tag{23}
\]

Here \(20736=36\cdot4\cdot36\cdot4\),
\(82944=36\cdot4\cdot36\cdot16\),
\(145152=36\cdot4\cdot252\cdot4\), and
\(362880=36\cdot4\cdot252\cdot10\).
There is no additional suppressed spinor or color sum.

Using (7), (23) is at most

\[
\begin{aligned}
\frac{e^{-N|\log(1+m)|/6}}{N^3}
\sum_{\boldsymbol k\ne0}
\Bigg[
4002048\sinh^2\omega_b
+\left(3919104|\log(1+m)|+\frac{362880}{N}\right)
\sinh\omega_b
\Bigg]e^{-N\omega_b/3}.
\end{aligned}
\tag{24}
\]

The complete grid sums already proved in the preceding signal-window
calculation are

\[
\sum_{\boldsymbol k\ne0}\sinh\omega_b\,e^{-N\omega_b/3}
\le \frac{4\pi}{N}\,10680,
\]
\[
\sum_{\boldsymbol k\ne0}\sinh^2\omega_b\,e^{-N\omega_b/3}
\le \frac{16\pi^2}{N^2}\,210480.
\tag{25}
\]

For completeness, these follow by keeping the full centered spatial
grid, using \(\sinh\omega_b\le2|\boldsymbol k|\) and
\(\omega_b\ge|\boldsymbol k|/\pi\), and summing every integer shell.
The max-norm shell of radius \(r\ge1\) has \(24r^2+2\) points and
\(r\le|\boldsymbol n|<2r\). Its two bounds are

\[
48\sum_{r\ge1}r^3(2/3)^r+
4\sum_{r\ge1}r(2/3)^r=10680,
\]
\[
96\sum_{r\ge1}r^4(2/3)^r+
8\sum_{r\ge1}r^2(2/3)^r=210480.
\tag{26}
\]

The zero spatial mode retains the nonconstant electric residue and
the compact harmonic curvature: the complete electric covariance is
\(-2/N\) and the complete magnetic covariance is \(1/N\).
Their absolute sum over all six planes is \(9/N\). Equations (13)
and (18), including their contacts, consequently give

\[
\frac{144}{N^4}e^{-N|\log(1+m)|/6}
\tag{27}
\]

for the undifferentiated Taylor sum, and

\[
\frac{360+288N|\log(1+m)|}{N^5}
e^{-N|\log(1+m)|/6}
\tag{28}
\]

for either differentiated Taylor sum.
Here \(\omega_f=|\log(1+m)|\) and
\(\sinh|\log(1+m)|\le2|\log(1+m)|\) on (1).

Using \(\pi<4\), the constant in the complete undifferentiated bound
is at most

\[
144+20736\cdot16\cdot10680
=3543367824<4\cdot10^9.
\tag{29}
\]

The constant and linear coefficients in the complete differentiated
bound are, respectively,

\[
4002048\cdot256\cdot210480+
362880\cdot16\cdot10680+360
=215703881073000<3\cdot10^{14},
\]
\[
3919104\cdot16\cdot10680+288
=669696491808<3\cdot10^{14}.
\tag{30}
\]

This proves (3) and (4). The Taylor coefficient product rule, with
all orders retained, and the two original determinant terms give
(5), because

\[
2(4\cdot10^9)(3\cdot10^{14})
<3\cdot10^{24}.
\tag{31}
\]

These bounds concern derivatives of the identified reference rational
function. No interchange of the infinite Taylor sum with an
\(N\)-dependent interacting weak-coupling limit is asserted.

The explicit positive determinant bound in the preceding proof,
equation (28), also gives a quantitative *relative* response at the
same signal scale. Taking the first coefficient in (5) and dividing
by that proved lower bound yields

\[
\begin{aligned}
\frac{|\partial_m\delta_{N,0}(m)|}{N\delta_{N,0}(m)}
\le{}&
\frac{10^{24}(1+1/2592+2\pi^2/81)^2\sinh^2\pi}
 {96\sinh(2/3)}
[1+N|\log(1+m)|]\\
&\times\exp\!\left[
\frac{2\pi}{\sqrt{1-1/2592}}
+\frac{2\pi^2}{9(1-1/2592)}
+\frac{2N|\log(1+m)|}{3}\right].
\end{aligned}
\tag{31a}
\]

On \(|m|\le M/N\), replace every \(N|\log(1+m)|\) on the right
by \(M/(1-1/2592)\). This is an explicit period-independent bound
for the logarithmic reference determinant response to \(z=Nm\).
It is not a substitute for the relative interacting response after
the coarse integrations.

## 5. Exact nearest complex mass poles of the original currents

The original Fourier inverse can have poles only at

\[
m=-\sum_{\mu=0}^3(1-\cos k_\mu)
\ \pm i\sqrt{\sum_{\mu=0}^3\sin^2k_\mu},
\quad
k_0=(2j+1)\pi/N,\quad k_\ell=2\pi n_\ell/N.
\tag{32}
\]

The exact identity

\[
\begin{aligned}
&\left[\sum_\mu(1-\cos k_\mu)\right]^2+
\sum_\mu\sin^2k_\mu\\
&\qquad=
2\sum_\mu(1-\cos k_\mu)
+2\sum_{\mu<\nu}(1-\cos k_\mu)(1-\cos k_\nu)
\end{aligned}
\tag{33}
\]

shows that their minimum modulus is \(2\sin(\pi/(2N))\).
Equality requires spatial momentum zero and
\(k_0=\pm\pi/N\). Every nonzero spatial momentum is therefore regular
at \(m=e^{\pm i\pi/N}-1\).

At spatial zero, the original temporal entries in (8) reduce to

\[
U(t)=
\frac{(1+m)^{N-t-1}+(1+m)^{t-1}}
 {2((1+m)^N+1)},
\]
\[
(b-\cosh\omega_f)H(t)=
\frac{(1+m)^{N-t-1}-(1+m)^{t-1}}
 {2((1+m)^N+1)}.
\tag{34}
\]

These rational expressions give their analytic continuation across
the real-mass energy convention without an absolute-value branch.
At \(t=N/3\), their residues at \(m=e^{i\pi/N}-1\) are exactly

\[
\operatorname*{Res}_{m=e^{i\pi/N}-1} U(t)
=-\frac{i\sqrt3}{2N},\qquad
\operatorname*{Res}_{m=e^{i\pi/N}-1}
[(b-\cosh\omega_f)H(t)]
=\frac1{2N}.
\tag{35}
\]

For example the numerators after dividing by the derivative of
\((1+m)^N+1\) become
\((e^{-i\pi t/N}-e^{i\pi t/N})/(2N)\) and
\((e^{-i\pi t/N}+e^{i\pi t/N})/(2N)\).

The full zero-spatial clover contraction, including its harmonic
part, gives before the time difference

\[
\begin{array}{c|cc}
\text{sink} & \text{first original trace} & \text{second original trace}\\ \hline
\chi &
-12(b-\cosh\omega_f)H/N^4 & 36U/N^4\\
T_0 &
24U/N^4 & -24(b-\cosh\omega_f)H/N^4\\
S_0 &
-12U/N^4 & 36(b-\cosh\omega_f)H/N^4 .
\end{array}
\tag{36}
\]

Both thermal images obey exactly

\[
\partial_0^c U
=-\frac{(1+m)-(1+m)^{-1}}2\,(b-\cosh\omega_f)H,
\]
\[
\partial_0^c[(b-\cosh\omega_f)H]
=-\frac{(1+m)-(1+m)^{-1}}2\,U.
\tag{37}
\]

Since all nonzero spatial contributions are analytic at the chosen
pole, (35)–(37) compute the residues of the **full** reference channels:

\[
\begin{array}{c|c}
\text{full channel}&
\displaystyle\operatorname*{Res}_{m=e^{i\pi/N}-1}\\ \hline
c_{1,0}&-6/N^5\\
c_{2,0}&-18i\sqrt3/N^5\\
\tau_{1,0}&-12i\sin(\pi/N)/N^5\\
\tau_{2,0}&12\sqrt3\sin(\pi/N)/N^5\\
s_{1,0}&6i\sin(\pi/N)/N^5\\
s_{2,0}&-18\sqrt3\sin(\pi/N)/N^5 .
\end{array}
\tag{38}
\]

In particular the full \(c_{2,0}\) has a nonzero simple pole at both
nearest points. Its exact Taylor radius about \(m=0\) is therefore

\[
\boxed{\quad 2\sin\!\left(\frac{\pi}{2N}\right).\quad}
\tag{39}
\]

The \(1/N\) mass scale in (3) cannot be replaced by any fixed positive
radius for the complete individual reference currents.

## 6. The full Ward ratio cancels those poles

The original reference Ward ratio is

\[
\mathfrak m_{N,0}(m)=
\frac{s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}}
 {c_{1,0}\tau_{2,0}-c_{2,0}\tau_{1,0}}.
\tag{40}
\]

The leading Laurent coefficients from (38) are

\[
\begin{aligned}
&\lim_{m\to e^{i\pi/N}-1}
(m-e^{i\pi/N}+1)^2\delta_{N,0}(m)\\
&\qquad =
\frac{(-6)(12\sqrt3\sin(\pi/N))
-(-18i\sqrt3)(-12i\sin(\pi/N))}{N^{10}}\\
&\qquad =
\frac{144\sqrt3\sin(\pi/N)}{N^{10}}\ne0,
\end{aligned}
\tag{41}
\]

and

\[
\begin{aligned}
&\lim_{m\to e^{i\pi/N}-1}
(m-e^{i\pi/N}+1)^2
[s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}]\\
&\qquad =
\frac{(-18\sqrt3\sin(\pi/N))(-12i\sin(\pi/N))
-(6i\sin(\pi/N))(12\sqrt3\sin(\pi/N))}{N^{10}}\\
&\qquad =
\frac{144i\sqrt3\sin^2(\pi/N)}{N^{10}}.
\end{aligned}
\tag{42}
\]

Terms involving nonzero spatial momentum have at most a simple pole
and cannot change either double-pole coefficient. Multiplying both
numerator and denominator by the displayed quadratic factor produces
analytic functions with nonzero denominator at the point. Thus (40)
has a removable singularity there, with the exact continued value

\[
\boxed{\quad
\mathfrak m_{N,0}(e^{i\pi/N}-1)=i\sin(\pi/N),\qquad
\mathfrak m_{N,0}(e^{-i\pi/N}-1)=-i\sin(\pi/N).
\quad}
\tag{43}
\]

The second identity follows either by the same calculation or by
complex conjugation of the full real-coefficient reference functions.

The compact harmonic term is material to (41). If it were deleted,
the electric zero-spatial coefficient would be \(-3/N\) and the
magnetic coefficient zero. The resulting rank-deficient current
contractions have zero determinant double-pole coefficient. This
deletion is only a verifier negative control; it is not used in
(3)–(43).

The individual-current Taylor radius (39) therefore supplies no
obstruction to a larger analytic domain for the Ward ratio. It also
supplies no interacting pole theorem. This exact cancellation
respects the existing cancellation of the common physical partition
in the original Ward ratio.

## 7. What this adds and what remains

PR81 already establishes the ordered scaled-mass limit in \(C^1\),
its all-large-fixed-period roots, and the root displacement of order
\(N^{-4}\). PR163 already has the constructive period-42 root and its
bare derivatives. Those facts are not new results of this packet.

The new result is the complete summable mass-response bound
(3)–(5), including all temporal contacts and the compact harmonic
mode, together with the exact full-current pole residues (38) and the
removable full Ward-ratio values (43).
The accompanying verifier checks the algebra on all four spinor and
three color coordinates, the complete finite-time inverse and its
mass coefficients, the contact errors as negative controls, the
zero-spatial six-plane contractions, the pole identities and the
exact outward constants. These finite checks support the displayed
analytic proof; they do not replace its uniform argument.

The missing B08 estimate remains a full interacting source-factor
error and its mass/coupling response at the original current
determinant scale after both independent coarse integrations, followed
by the determinant margin, physical slope, endpoint signs and
trajectory-domain bounds. A separate common physical partition lower
bound is unnecessary for the direct Ward-ratio comparison.

