# An explicit constructed critical center and endpoint margins for the complete reference

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, /root/b08_tuned_reference.  
Issue149 / original Wilson B08 under Issue104; PR166.  
Scientific parent: 85a71d868a5a6b88578bade39c07d9ea1f82cf40.  
Inspected main: d752d60d42443378ada25f04e6d5d80e5b13b9bc.

The previous compact-root theorem proves qualitative ordered convergence
and a reference root on the scale N to the power minus four. This note
adds explicit finite-period derivative bounds, a uniquely constructed
reference critical center, and two-sided endpoint margins after that
actual reference recentering. It does not construct the interacting
additive mass shift. No physical spectral gap or clustering hypothesis
is used. B08 remains open and the accepted Wilson score remains 40.

## 1. Original mass prescription and quantitative statement

Keep the original full probe chi, both original spinor readouts, the
currents S_0 and T_0, all four spinor positions, three colors, every
spatial momentum, both thermal images, and the compact harmonic curvature.
The subscript zero is the complete compact reference of
[the original root theorem](sources/reference_root.md): first divide each
two-current amplitude by g squared, then take g to zero at each fixed N.
The original scalar quantities are

\[
\delta_{N,0}=c_{1,0}\tau_{2,0}-c_{2,0}\tau_{1,0},\qquad
\mathfrak m_{N,0}
=\frac{s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}}{\delta_{N,0}}.
\tag{1}
\]

The complete all-period theorem proves delta strictly positive in the
original signed cap and the original mass in (1) strictly positive at
zero bare mass. It does not establish an interacting margin.

**Theorem.** For

\[
3\mid N,\qquad N\ge10^{37},\qquad t=N/3,
\tag{2}
\]

the entire original interval |m| at most 2/N lies in the signed cap and
obeys

\[
\boxed{\quad
\frac{99}{100}\le\partial_m\mathfrak m_{N,0}(m)
\le\frac{101}{100},\qquad |m|\le2/N.
\quad}
\tag{3}
\]

The full reference zero-mass bias has the explicit bound

\[
\boxed{\quad
0<\mathfrak m_{N,0}(0)\le\frac{4\cdot10^{41}}{N^4}.
\quad}
\tag{4}
\]

Consequently the original Ward mass has exactly one real zero in
[-2/N,2/N]. Denote this actual zero by the existing critical-center
notation m_{*,N,0}. It satisfies

\[
\boxed{
-\frac{8\cdot10^{41}}{N^4}<m_{*,N,0}<0,
\qquad
\frac{100}{101}\mathfrak m_{N,0}(0)
\le -m_{*,N,0}
\le\frac{100}{99}\mathfrak m_{N,0}(0).
}
\tag{5}
\]

Its approximation by the negative of the exact zero-mass readout has
the following explicit error, with no fitted coefficient:

\[
\boxed{
\left|m_{*,N,0}+\mathfrak m_{N,0}(0)\right|
\le\frac{2\cdot10^{113}}{N^6}.
}
\tag{6}
\]

Evaluating the unchanged original source ratio at this constructed
reference center gives

\[
\boxed{\begin{aligned}
\frac{99}{100N}
&\le\mathfrak m_{N,0}(m_{*,N,0}+1/N)
\le\frac{101}{100N},\\
-\frac{101}{100N}
&\le\mathfrak m_{N,0}(m_{*,N,0}-1/N)
\le-\frac{99}{100N}.
\end{aligned}}
\tag{7}
\]

For every |m| at most 1/N the complete recentered chart also satisfies

\[
\left|\mathfrak m_{N,0}(m_{*,N,0}+m)-m\right|
\le\frac{|m|}{100},\qquad
\frac{99}{100}\le
\frac{d}{dm}\mathfrak m_{N,0}(m_{*,N,0}+m)
\le\frac{101}{100}.
\tag{8}
\]

## 2. Complete source-series inputs and the exact mass cancellation

For the original domain 3 dividing N, N at least one million,
|m| at most 1/2592, the pinned
[reference residual theorem](sources/reference_defect.md), equation (38),
and [mass-series theorem](sources/mass_jets.md), equations (4) and (5), give

\[
\begin{aligned}
&\sum_{n\ge0}\frac1{n!(4N)^n}
\left|\partial_m^n
\left[s_{i,0}+
\frac{(1+m)-(1+m)^{-1}}2c_{i,0}\right]\right|\\
&\hspace{12mm}\le
10^{18}(1+N|m|)^3N^{-7}e^{-N|\log(1+m)|/6},\\
&\sum_{n\ge0}\frac{|\partial_m^n\tau_{i,0}|}{n!(4N)^n}
\le3\cdot10^{14}[1+N|\log(1+m)|]
N^{-5}e^{-N|\log(1+m)|/6},\\
&\sum_{n\ge0}\frac{|\partial_m^n\delta_{N,0}|}{n!(4N)^n}
\le3\cdot10^{24}[1+N|\log(1+m)|]
N^{-9}e^{-N|\log(1+m)|/3}.
\end{aligned}
\tag{9}
\]

The same residual theorem, equation (39), gives the positive real floor

\[
\delta_{N,0}(m)\ge
\frac{e^{-N|\log(1+m)|}}{25000N^9}.
\tag{10}
\]

These are complete coefficient-series bounds: every propagator contact,
spatial-zero mass coefficient, source product and denominator response is
included. In particular no derivative is obtained by differentiating an
absolute inequality.

The exact numerator cancellation in the original ratio is

\[
\begin{aligned}
&\mathfrak m_{N,0}(m)-\frac{(1+m)-(1+m)^{-1}}2\\
&=\frac{
\left[s_{2,0}+\frac{(1+m)-(1+m)^{-1}}2c_{2,0}\right]\tau_{1,0}
-\left[s_{1,0}+\frac{(1+m)-(1+m)^{-1}}2c_{1,0}\right]\tau_{2,0}}
{\delta_{N,0}}.
\end{aligned}
\tag{11}
\]

The scalar factor in this equation is retained exactly. Its harmonic
residual vanishes only after the complete harmonic contribution is kept.
No shift of the underlying physical action is asserted in (11).

For |m| at most 2/N inside the signed cap,

\[
1+N|m|\le3,\qquad
N|\log(1+m)|\le\frac{5184}{2591}<3,\qquad
1+N|\log(1+m)|<4,
\]

\[
\exp\!\left[\frac23N|\log(1+m)|\right]<e^2<9.
\tag{12}
\]

The complete coefficient-series norm of the numerator in (11), divided
by the real denominator floor (10), is therefore at most

\[
\frac{
2(27\cdot10^{18})(12\cdot10^{14})\,25000\cdot9}{N^3}
=\frac{14580000000000000000000000000000000000000}{N^3}
<\frac{2\cdot10^{40}}{N^3}.
\tag{13}
\]

The corresponding full denominator-series norm divided by the same
real floor is at most

\[
3\cdot10^{24}\cdot4\cdot25000\cdot9
=27\cdot10^{29}<3\cdot10^{30}.
\tag{14}
\]

The first coefficient costs exactly 4N. Applying the full quotient rule
to (11), with both its numerator and its denominator differentiated,
gives

\[
\boxed{
\left|\partial_m\left[
\mathfrak m_{N,0}(m)-\frac{(1+m)-(1+m)^{-1}}2\right]\right|
\le\frac{8\cdot10^{40}(1+3\cdot10^{30})}{N^2}.
}
\tag{15}
\]

The second coefficient, when needed, similarly gives the explicit
complete curvature bound

\[
\left|\partial_m^2\left[
\mathfrak m_{N,0}(m)-\frac{(1+m)-(1+m)^{-1}}2\right]\right|
\le\frac{64\cdot10^{40}(1+3\cdot10^{30})^2}{N}.
\tag{16}
\]

For (16), the four quotient terms have coefficients 1,-2,-1,2.
The first and second coefficient costs 4N and 32N squared give the
factor 32N squared times the square of the bracket in (14). No uniform
third derivative of the complete Gaussian integration map is used.

The exact elementary derivative satisfies

\[
\frac{d}{dm}\frac{(1+m)-(1+m)^{-1}}2
=\frac{1+(1+m)^{-2}}2,
\]

\[
\left|\frac{1+(1+m)^{-2}}2-1\right|
=\frac{|m|\,|2+m|}{2(1+m)^2}
\le2|m|\le\frac4N.
\tag{17}
\]

The middle inequality follows on the full signed cap from
2+1/2592 less than 4(1-1/2592) squared. Consequently

\[
\left|\partial_m\mathfrak m_{N,0}-1\right|
\le\frac4N+
\frac{8\cdot10^{40}(1+3\cdot10^{30})}{N^2}
<\frac1{100}
\qquad(N\ge10^{37}).
\tag{18}
\]

This proves (3). All bounds in (13)–(18) apply to the full original
ratio rather than a selected momentum or a single-current surrogate.

## 3. The full zero-mass bias has four inverse powers

The [all-period sign theorem](sources/all_period.md), equation (34),
already proves strict positivity of the original mass at m zero.
For its quantitative upper bound, the
[complete reference Gram calculation](sources/reference_gram.md),
equation (38), proves

\[
|s_{2,0}(0)|<5\cdot10^{22}N^{-8}.
\tag{19}
\]

A matching bound on the complete second T-current readout is needed.
Use the inherited w, b, E, B, omega_b, omega_f, G_+, G_-, H and U from
the all-period proof. At m zero the exact scalar is

\[
b-\cosh\omega_f
=\frac{w^2+\sum_j(1-\cos k_j)^2}{2(1+w)}
\le w^2\le\frac{\sinh^4\omega_b}{4}.
\tag{20}
\]

The original complete source table, equation (10) of that proof, gives

\[
\tau_{2,0}(0)
=-\frac{12}{N^3}\sum_{\boldsymbol k\ne0}
E(b-\cosh\omega_f)\,\partial_0^c(G_+H).
\tag{21}
\]

The spatial-zero term in the full sum is exactly zero at this mass;
both thermal images and the harmonic curvature were included before
this cancellation. No nonzero spatial mode is removed.

The complete centered product is exactly

\[
\partial_0^c(G_+H)
=-\sinh\omega_b\cosh\omega_f\,G_-H
-\cosh\omega_b\,G_+U.
\tag{22}
\]

Use E at most 2 sinh squared omega_b, cosh omega_f less than eight,
cosh omega_b at most seven, and the complete image bounds

\[
G_-\le\frac{e^{-t\omega_b}}{\sinh\omega_b},\qquad
G_+\le\frac{2e^{-t\omega_b}}{\sinh\omega_b},\qquad
|H|\le16N e^{-t\omega_f/2},\qquad |U|\le4e^{-t\omega_f/2}.
\tag{23}
\]

The latter two follow from the full mass series in (9), including its
contacts, as detailed in the residual proof. For the first boson bound,
the exact two-image formula at t=N/3 gives

\[
G_-(N/3)
=\frac{e^{-N\omega_b/3}}
{2\sinh\omega_b[1+e^{-N\omega_b/3}+e^{-2N\omega_b/3}]}
\le\frac{e^{-N\omega_b/3}}{\sinh\omega_b}.
\]

The second is the imported complete image bound. Equations (20)–(23) give

\[
|\tau_{2,0}(0)|\le\frac1{N^3}
\sum_{\boldsymbol k\ne0}
\left[768N\sinh^6\omega_b+336\sinh^5\omega_b\right]
e^{-N\omega_b/3}.
\tag{24}
\]

The complete shell constants in the residual proof, equation (35), are
3508782788121722880 for power six and 5557831965081600 for power five.
Thus

\[
\boxed{
|\tau_{2,0}(0)|\le
\frac{2696612612817750589440}{N^8}
<\frac{3\cdot10^{21}}{N^8}.
}
\tag{25}
\]

At zero mass, (9) gives |s_{1,0}| at most 10^{18}/N^7 and
|tau_{1,0}| at most 3 times 10^{14}/N^5. Combining these, (19),
(25), and (10), while retaining both numerator products in (1), yields

\[
\begin{aligned}
0<\mathfrak m_{N,0}(0)
&\le\frac{25000}{N^4}
\left[15\cdot10^{36}+\frac{3\cdot10^{39}}{N^2}\right]\\
&\le\frac{375000000075000000000000000000000000000000}{N^4}
<\frac{4\cdot10^{41}}{N^4}
\quad(N\ge10^6).
\end{aligned}
\tag{26}
\]

This proves (4). The full ratio, full determinant and the second product
in its numerator have all been retained.

## 4. Construction, uniqueness, and exact recentered endpoints

The denominator in (1) is strictly positive on [-2/N,2/N] by (10).
The complete coefficient-series inputs show that the original Ward mass
is continuously differentiable there. Equation (3) makes it strictly
increasing. The proposed left endpoint lies in that interval because
8 times 10^{41} is less than N cubed on (2). Equations (3) and (4) give

\[
\begin{aligned}
\mathfrak m_{N,0}(-8\cdot10^{41}/N^4)
&\le\mathfrak m_{N,0}(0)
-\frac{99}{100}\frac{8\cdot10^{41}}{N^4}\\
&\le-\frac{98\cdot10^{41}}{25N^4}<0.
\end{aligned}
\tag{27}
\]

The intermediate value theorem therefore constructs a zero between
this endpoint and zero. Strict monotonicity proves uniqueness on the
entire interval [-2/N,2/N]. Integrating (3) from that zero to zero bare
mass proves the two relative inequalities in (5).

For the improved center estimate, integrate the exact derivative error
between the constructed zero and zero. On this shorter interval,
|m| is at most 8 times 10^{41}/N^4, so (15), (17), and (5) give

\[
\begin{aligned}
\left|m_{*,N,0}+\mathfrak m_{N,0}(0)\right|
&\le\frac{8\cdot10^{41}}{N^4}
\left[\frac{16\cdot10^{41}}{N^4}
+\frac{8\cdot10^{40}(1+3\cdot10^{30})}{N^2}\right]\\
&\le\frac{2\cdot10^{113}}{N^6}.
\end{aligned}
\tag{28}
\]

The last rounding follows already from
128 times 10^{82} plus 64 times 10^{81} times (1+3 times 10^{30})
being less than 2 times 10^{113}. This proves (6).

The bound in (5) is strictly less than 1/N on (2). Consequently every
point m_{*,N,0}+m with |m| at most 1/N lies in [-2/N,2/N]. Integrating
(3) from the actual zero to either endpoint proves (7); integrating
the derivative error from one proves (8). The entire original mass
prescription remains in use throughout this argument.

## 5. B08 interface and verification

This theorem constructs the reference center instead of presupposing a
reference compensator. Its endpoint margins and its one-percent derivative
bound are explicit at each admitted period. It strengthens the qualitative
ordered compact-root result by quantitative finite-period constants and
the exact center comparison (5)–(6).

It does not match this reference center to the interacting bare critical
mass. In particular an interacting shift on the scale K_0/log N is not
contained in the unshifted interval [-2/N,2/N] merely because N is large.
Any interacting comparison must construct and control its actual additive
shift and retain the opposite reference compensator in the full action.
The reference inequalities above alone supply neither that shift nor its
coupling response, the full two-coarse comparison, or trajectory-domain
membership. The common partition still cancels; no new quantitative
partition bound or physical spectral-gap premise is introduced.

Run python3 -I -B verify_constructed_reference_mass_chart.py --check.
The verifier checks the complete source-quotient identities and derivatives,
the exact constants and endpoint arithmetic, the zero-mass T-current bound,
and all imported byte identities. A full N=12, t=N/3 fixture keeps all
1728 spatial modes, all twelve thermal positions, every spinor/color
coefficient through the complete source table, the harmonic term, and
mass coefficients through order two. Its regrouping uses exact spatial
symmetry multiplicities. It is a finite identity check, not a numerical
replacement for the all-period proof or evidence for the interacting
trajectory. Separate internal AI review is required.
