# An explicit admissible original Wilson field with nonzero current determinant and zero conditional mass

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/thermal_mass_sign`. 27 November 2026, America/Los_Angeles.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Immutable input: `7975559cfced4d02dced8ed40a9e011bf7b3771c`.

This is an original-field obstruction to a pointwise endpoint argument.
It proves neither a gauge-integrated endpoint sign nor a tuned physical
mass. No field in the physical integration is removed. The complete
original Wilson matrix, all four spinors, all three colors, the full
Majorana Pfaffian, every clover leaf and the thermal seam remain.

The new point is quantitative: the field lies inside the stated small
plaquette domain, its entire original inverse and Pfaffian have explicit
bounds, its original conditional current determinant is nonzero, and its
conditional Ward readout is exactly zero at both original bare endpoints.
The construction works at every admitted period, not only in a small
auxiliary thermal matrix.

## 1. Original coefficients and the exact field

Use precisely the action, currents and source normalization of
[the original Ward theorem](sources/current_and_ward.md) and
[the original mass condition](sources/original_condition.md). Keep

\[
3\mid N,\qquad N\ge6,\qquad t=N/3,\qquad |m|\le1/2592.
\tag{1}
\]

Arguments `m;U` on the original coefficients mean that all original
Majorana variables are integrated, with the gauge field held fixed, and
the result is divided by its entire original oriented Pfaffian. These
are conditional coefficients, explicitly distinct from the fully gauge
integrated physical coefficients. Section 3 proves that this conditional
denominator is positive on the entire field family and mass cap.

Set every link in a given direction to the following constant matrix:

\[
\begin{aligned}
U_0(x)&=\exp(i\pi\sigma_3/N),\\
U_1(x)&=
\frac{I+i\,2^{-4N}N^{-6}\sigma_1}
 {\sqrt{1+2^{-8N}N^{-12}}},\\
U_2(x)&=U_3(x)=I.
\end{aligned}
\tag{2}
\]

The original Pauli matrices and generators `T_a=-i sigma_a/2` are
unchanged. Every link in (2) belongs to SU(2), and constant links are
periodic for both odd and even N. The temporal holonomy is `-I` in the
fundamental representation and the identity in the adjoint representation.
The original fermion boundary condition is still antiperiodic in time.

All four ordered `01` clover leaves, with the order specified by the
original Ward theorem, give

\[
F_{01}(x)=
-i\sigma_2\sin(2\pi/N)
\frac{2^{-4N}N^{-6}}{1+2^{-8N}N^{-12}},
\qquad
F_{02}=F_{03}=F_{12}=F_{13}=F_{23}=0.
\tag{3}
\]

Thus the original color-two curvature coefficient is the positive number

\[
F_{01}^{\,2}
=2\sin(2\pi/N)
\frac{2^{-4N}N^{-6}}{1+2^{-8N}N^{-12}}>0.
\tag{4}
\]

The superscript `2` in (4) is the original color index. Parentheses and
an outer exponent below denote ordinary scalar powers of this coefficient.
No color of the fermion matrix has been removed. The source couples to
color two because the actual full curvature of (2) has that value.

To check (3), multiply the unchanged matrices in (2) in all four
original orders. The complete leaves are

\[
U_0U_1U_0^{-1}U_1^{-1},\quad
U_1U_0^{-1}U_1^{-1}U_0,\quad
U_0^{-1}U_1^{-1}U_0U_1,\quad
U_1^{-1}U_0U_1U_0^{-1}.
\]

One eighth of the sum of each leaf minus its inverse is exactly the
right side of (3). Both occurrences of each direction-one square-root
denominator multiply to `1+2^(-8N)N^(-12)`. The direction-zero difference
is `exp(2i pi/N)-exp(-2i pi/N)=2i sin(2pi/N)`; summing all four orders
cancels the other two Pauli coefficients. Every other plaquette is the
identity, proving all the zero statements in (3).

The complete gauge action and plaquette bound are

\[
S_W(U)=
\frac{8N^4\sin^2(\pi/N)}{2^{8N}N^{12}+1},
\tag{5}
\]
\[
\max_p\|I-\operatorname{Ad}U_p\|
\le 4\,2^{-4N}N^{-6}
\le\frac1{195689447424}
<\frac1{155520}.
\tag{6}
\]

Indeed, the trace of the nontrivial plaquette is
`2-4 sin^2(pi/N)/(2^(8N)N^12+1)`, its fundamental distance from the
identity is `2 sin(pi/N)/sqrt(2^(8N)N^12+1)`, and the adjoint distance
is at most twice this value. The last rational comparison uses the
largest admitted link parameter, at N=6. It is not an assumption about
typical fields or a probability estimate.

## 2. The physical current relation on this field

The complete curvature in (3) is purely electric. The original currents
therefore satisfy, with every output spinor position retained,

\[
\chi(x)=F_{01}^{\,2}\gamma_0\gamma_1\lambda^2(x),\qquad
T_0(x)=F_{01}^{\,2}\gamma_1\lambda^2(x),\qquad
S_0(x)=-F_{01}^{\,2}\gamma_1\lambda^2(x)=-T_0(x).
\tag{7}
\]

This is evaluation of the original currents at the original field (2),
not a choice of an electric-only replacement current. The full operator
and Berezin integral still contain all three color fields. The same
identity holds for the original spatial sums and their centered time
differences. Consequently

\[
\begin{aligned}
s_i(m;U)=-\tau_i(m;U),\qquad
\tau_1(m;U)=\partial_0^cc_2(m;U),\qquad
\tau_2(m;U)=\partial_0^cc_1(m;U),
\end{aligned}
\tag{8}
\]

and the original conditional mass numerator is exactly

\[
s_2(m;U)\tau_1(m;U)-s_1(m;U)\tau_2(m;U)=0.
\tag{9}
\]

Only the exact current identities are used in (8)–(9). The physical
Ward identity `s_i+b_i+m c_i=0` requires the original gauge integration
and is **not invoked at fixed U**. In particular, the conditional
difference `mathfrak m(m;U)-m` below is only the difference of the
conditional Cramer readout and the bare mass. It is not identified with
the conditional `B_0` quotient. All original gauge-force and cubic
terms in that Ward identity remain in the physical problem.

It remains essential to prove that its determinant is nonzero. Neither
(7) nor (9) alone establishes that fact.

## 3. Entire original inverse and positive Pfaffian

First replace only U1 by the identity in the original Wilson matrix.
All links in U0, all spatial sites, all colors and all original fermion
boundary conditions remain. Its full spatial Fourier transform includes
every original momentum. The temporal adjoint phases are zero and
`+-2pi/N`; the latter merely permute the original antiperiodic temporal
momenta. The square of each full singular value is

\[
\sum_{\mu=0}^3\sin^2p_\mu
+\left[m+\sum_{\mu=0}^3(1-\cos p_\mu)\right]^2,
\tag{10}
\]

where spatial momenta are periodic and all three original temporal
color phase sets are retained. When `p_0` is not pi modulo two pi,
its sine has absolute value at least `sin(pi/N)>=2/N`. For odd N the
remaining temporal value pi has Wilson diagonal at least
`2-1/2592>1>=2/N`. This explicitly covers the odd-period case; the
sine bound is not incorrectly applied to its pi mode. Thus

\[
\|D_W(m;U_1=I)^{-1}\|\le N/2
\quad\text{throughout (1)}.
\tag{11}
\]

Restoring every direction-one link in (2) changes the full operator by
at most `2^(1-4N)N^(-6)`. To see this without a volume
loss, retain both complete direction-one hopping terms. Their spin
factors satisfy `(I-gamma_1)(I+gamma_1)=0`; their spatial shifts and
adjoint transports are unitary. The norm is therefore at most the
norm of the full adjoint rotation difference, which is
`2/sqrt(2^(8N)N^12+1)<=2^(1-4N)N^(-6)`.
Both spin factors and all four spinor rows remain.

Since `2^(1-4N)N^(-6)<=1/N`, the reverse triangle inequality and the full resolvent
identity give

\[
\boxed{\|D_W(m;U)^{-1}\|\le N,}
\tag{12}
\]
\[
\|D_W(m;U)^{-1}-D_W(m;U_1=I)^{-1}\|
\le N^2\,2^{-4N}N^{-6}.
\tag{13}
\]

These estimates apply to the entire `12N^4`-dimensional original matrix.
No small collection of modes is substituted for it.

The original real structure also makes these conditional scalar readouts
real. In the source's full Clifford representation, the real matrix
`gamma_5 C` obeys
`(gamma_5 C) conjugate(gamma_mu) (gamma_5 C)^(-1)=gamma_mu`
and `(gamma_5 C)^T C (gamma_5 C)=C`. All adjoint transports and the
thermal seam are real. The same identities apply to the complete
curvature-current rows, whose color coefficients are real, and to the
two original trace functionals. Complex conjugation of the full
conditional contraction therefore returns the same scalar. This
justifies the real inequalities for c2 and delta below; reality is not
inferred merely from their proximity to the real comparison formula.

The [original reality and positive-mass theorem](sources/positive_mass_contact.md)
fixes the real Pfaffian orientation. The entire mass cap remains
invertible by (12), so continuity from its positive endpoint makes the
original oriented Pfaffian positive throughout this cap. Every full
singular value is at least `1/N`. Therefore

\[
\boxed{w_m(U)\ge N^{-6N^4}>0.}
\tag{14}
\]

This is the original full Pfaffian, not the determinant of a selected
momentum block. The factor `6N^4` is exactly half the original Majorana
dimension. The finite-background inverse bound (12) is proved here;
it is not a physical mass-gap assumption.

## 4. Exact full spatial sum and both thermal orientations

The exact conditional two-fermion coefficient is the complete matrix
`D_W^{-1} C^{-1}` by the original Berezin identity. In the comparison
matrix with U1=I, perform the original full spatial sum in the first
current. Every original Fourier momentum is present before that sum;
the exact character sum is zero for each nonzero spatial momentum and
is `N^3` for zero momentum. This evaluates the prescribed source sum.
It does not delete those modes from the field or from the full Pfaffian.

For `1<=t<=N-1`, the resulting complete four-spinor propagator in its
color-two source contraction is exactly

\[
\begin{aligned}
&\sum_{\mathbf x}
\bigl(D_W(m;U_1=I)^{-1}\bigr)^{22}
 ((t,\mathbf x),(0,\mathbf0))\\
&=\frac{\cos(2\pi t/N)}{1+(1+m)^N}
\left[
(1+m)^{N-t-1}\frac{I+\gamma_0}{2}
-(1+m)^{t-1}\frac{I-\gamma_0}{2}
\right].
\end{aligned}
\tag{15}
\]

The two original thermal directions have their displayed opposite
signs. For example, the forward transport has Nth power `-I`, so
its full resolvent is the N-term geometric polynomial divided by
`1+(1+m)^N`; its backwards counterpart gives the other term in (15).
The complete color-two transport entry is `cos(2pi t/N)`.

The four original full Clifford traces needed for the two terms in
(15) are

\[
\begin{aligned}
&\operatorname{tr}\left[
C\gamma_0\gamma_1 C^{-1}
(\gamma_0\gamma_1)^T\right]=4,\\
&\operatorname{tr}\left[
C\gamma_0\gamma_1\gamma_0 C^{-1}
(\gamma_0\gamma_1)^T\right]=0,\\
&\operatorname{tr}\left[
C\gamma_0\gamma_0\gamma_1 C^{-1}
(\gamma_0\gamma_1)^T\right]=0,\\
&\operatorname{tr}\left[
C\gamma_0\gamma_0\gamma_1\gamma_0 C^{-1}
(\gamma_0\gamma_1)^T\right]=-4.
\end{aligned}
\tag{16}
\]

Every trace in (16) includes all four output spinors. The identities follow from
`(gamma_0 gamma_1)^T C=-C gamma_0 gamma_1` and
`(gamma_0 gamma_1)^2=-I`.

For the actual field (2), apply (13) to every term in the original
spatial sum, and use the full trace bound `|tr M|<=4||M||`.
No orthogonality improvement is needed for this error bound. It gives

\[
\left|\frac{c_1(m;U)}{(F_{01}^{\,2})^2}
-2\cos(2\pi t/N)
 \frac{(1+m)^{N-t-1}-(1+m)^{t-1}}{1+(1+m)^N}\right|
\le\frac{2^{2-4N}}{N},
\tag{17}
\]
\[
\left|\frac{c_2(m;U)}{(F_{01}^{\,2})^2}
+2\cos(2\pi t/N)
 \frac{(1+m)^{N-t-1}+(1+m)^{t-1}}{1+(1+m)^N}\right|
\le\frac{2^{2-4N}}{N}.
\tag{18}
\]

The factor on the right is exactly `4 N^3 N^2 2^(-4N)N^(-6)`. The same error
bound holds for each centered time difference, because both neighboring
errors enter with coefficient one half. The actual clover coefficient
is constant over spacetime and is retained on both source rows.
The comparison in (17)–(18) replaces only the inverse inside an exact
error estimate; it does not assert a nonzero clover at U1=I.

## 5. Explicit nonzero determinant and exact zero readout

Substitute the two complete comparison expressions from (17)–(18)
into `c_1 partial_0^c c_1-c_2 partial_0^c c_2`, retaining both neighboring
times. Before setting `t=N/3`, the exact result after division by the
fourth power of the curvature coefficient is

\[
\frac{4(1+m)^{N-2}[(1+m)+(1+m)^{-1}]}
 {[1+(1+m)^N]^2}
\sin(4\pi t/N)\sin(2\pi/N).
\tag{19}
\]

At the original separation `t=N/3`, this is exactly

\[
-\frac{2\sqrt3(1+m)^{N-2}[(1+m)+(1+m)^{-1}]
 \sin(2\pi/N)}{[1+(1+m)^N]^2}.
\tag{20}
\]

Every displayed comparison coefficient and its centered difference has
absolute value at most four: each thermal power divided by
`1+(1+m)^N` is at most one in the time range used. Hence (17)–(18)
and (8) give the complete determinant error

\[
\begin{aligned}
\left|\frac{\delta(m;U)}{(F_{01}^{\,2})^4}
+\frac{2\sqrt3(1+m)^{N-2}[(1+m)+(1+m)^{-1}]
 \sin(2\pi/N)}{[1+(1+m)^N]^2}\right|
\le16\frac{2^{2-4N}}N+2\left(\frac{2^{2-4N}}N\right)^2.
\end{aligned}
\tag{21}
\]

All four linear product errors and both quadratic errors are included.
For an elementary uniform lower bound on the magnitude in (20), use

\[
\tfrac12\le1+m\le2,\quad
(1+m)+(1+m)^{-1}\ge2,\quad
\sin(2\pi/N)\ge4/N,\quad
1+(1+m)^N\le2^{N+1}.
\]

Its magnitude is at least `2^(4-3N)/N`. The ratio of the right side
of (21) to half this lower bound is exactly

\[
2^{3-N}+\frac{2^{2-5N}}N
\le\frac18+\frac1{6\cdot2^{28}}<1.
\tag{22}
\]

Thus the actual original conditional determinant satisfies

\[
\boxed{
\frac{\delta(m;U)}{(F_{01}^{\,2})^4}
\le-\frac{2^{3-3N}}N<0
\qquad (|m|\le1/2592).
}
\tag{23}
\]

For completeness, the comparison expression in (18) at `t=N/3`
is positive. Both exponents `N-t-1` and `t-1` lie between zero and
`N-3`; since `1+m>=1/2`, each numerator term is at least `2^(3-N)`.
The denominator is at most `2^(N+1)`. Their quotient is therefore at
least `2^(3-2N)`, and hence at least the weaker `2^(1-2N)` used below.
Subtracting the error `2^(2-4N)/N<=2^(-2N)` gives

\[
\boxed{
\frac{c_2(m;U)}{(F_{01}^{\,2})^2}\ge2^{-2N}>0.
}
\tag{24}
\]

Equations (9), (14) and (23) prove the exact conditional readout

\[
\boxed{
\mathfrak m(m;U)
=\frac{s_2(m;U)\tau_1(m;U)-s_1(m;U)\tau_2(m;U)}
       {\delta(m;U)}=0
\quad\text{for every }|m|\le1/2592.
}
\tag{25}
\]

The other original Cramer readout is also determined exactly:

\[
A(m;U)=\frac{s_1(m;U)c_2(m;U)-s_2(m;U)c_1(m;U)}{\delta(m;U)}
=\frac{-\tau_1(m;U)c_2(m;U)+\tau_2(m;U)c_1(m;U)}{\delta(m;U)}=1.
\tag{25a}
\]

In particular, at the original bare endpoints the conditional
difference `mathfrak m(m;U)-m` has magnitude exactly `1/2592`.
It is not the conditional `B_0` ratio, as explained after (9).
The common full Pfaffian cancels
only in this conditional quotient. Before that cancellation, the
unnormalized conditional determinant is `w_m(U)^2 delta(m;U)` and
is nonzero by (14) and (23); its mass numerator is exactly zero.

All bounds are strict and uniform on the compact mass cap at each N.
Continuity therefore supplies a nonempty open set of original gauge
fields around (2), on which the full inverse exists, the original
Pfaffian and c2 stay positive, the conditional determinant stays
negative, and the conditional endpoint readouts have magnitude less
than `1/10368`. At either endpoint the conditional mass-shift magnitude
then exceeds `3/10368=1/3456`. Such sets have positive Haar measure.
No bound on their physical weight as N or the coupling varies is made.

## 6. Why this is not physical mass tuning

The physical coefficients integrate every original gauge variable
before forming the two independent products in the Ward numerator and
determinant. The constructed field is one actual background; it is not
the original probability law. The gauge-integrated coefficients need
not satisfy the conditional relation `s_i=-tau_i` from (8).

In fact, for the complete original currents at every gauge field,

\[
S_0+T_0=\gamma_0\chi^B.
\tag{26}
\]

The right side is zero on (2), but is not zero on the full compact
configuration space. After full integration, the original mass
numerator can equivalently be written

\[
(s_2+\tau_2)\tau_1-(s_1+\tau_1)\tau_2.
\tag{27}
\]

The complete magnetic-current derivative contributions in (27) remain.
There is no sign-preserving pairing or cancellation of those original
integrals supplied by (2)–(25).

The independent-history distinction can also be seen before gauge
integration. If only the first history obeys (8), the numerator kernel
becomes `tau_1(U) tau_2(V)-tau_2(U) tau_1(V)`, which is not identically
zero. If both histories were artificially restricted to pure-electric
fields, exchange of the histories would cancel its integral. The
original gauge integrations have no such restriction. At kernel fields,
the original unnormalized source minors retain their polynomial values;
no inverse representation is used to remove them.

Thus small plaquettes, a positive full Pfaffian, a complete inverse
bound and a nonzero conditional current determinant do not imply
pointwise physical endpoint margins. The open neighborhoods above
also rule out obtaining the proposed uniform pointwise mass-shift bound
`|mathfrak m-m|<=1/5184` merely from those background premises.
A proof for the actual integrated currents must control the full
magnetic/electric contributions and their relative weight. The
construction neither disproves nor proves such an integrated estimate.

In particular, (25) is not a tuned mass at the original logarithmic
coupling. It cannot complete B08.3. The original nonzero determinant
and scaled physical mass limit on one fixed running sequence remain
unproved. No additional milestone credit is claimed.

## 7. Verification scope

The adjacent exact verifier checks all four clover leaves and all six
plaquette planes; the complete four-spinor charge-conjugation signs;
every spatial character label in the stated finite tori; the entire
72-coordinate temporal, spinor and color comparison inverse at N=6;
both thermal orientations and every nonzero time readout there; the
general centered determinant identity; and every displayed rational
margin and independent-history scope control.

These are seven declared grouped exact checks, with source pins counted
separately. The written proof supplies the arbitrary-N argument. No
complete N=36 physical compact integral is evaluated, no physical gap
is assumed, and no finite fixture replaces the original field or source
content. Distinct internal AI analytic review is required; no external
human refereeing or formal proof verification is claimed.
