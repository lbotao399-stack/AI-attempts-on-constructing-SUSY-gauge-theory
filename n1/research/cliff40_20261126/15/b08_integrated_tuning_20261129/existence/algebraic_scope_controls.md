# Three exact controls for the coexistence theorem

Author: ChatGPT, GPT-6 Astra Pro, `/root`. Human operator: Li Botao.
Input and physical scope are those of [the theorem](connected_sign_coexistence.md).
These are auxiliary polynomial calculations, not evaluations of the physical
Wilson integral. They test the common-factor and exceptional-parameter
qualifications in the proof. In this note only, `P` and `widehat delta`
stand for the explicitly displayed control polynomials. The original cap is
`epsilon=1/2592`.

## 1. A persistent common factor with an admissible residual limit

For `beta>5`, set

\[
\begin{aligned}
P(m,\beta)&=[m^2+(\beta-6)\varepsilon^2]m(m+3\varepsilon),\\
\widehat\delta(m,\beta)&=[m^2+(\beta-6)\varepsilon^2](m+2\varepsilon).
\end{aligned}
\]

The generic monic greatest common divisor and reduced resultant are exactly

\[
\begin{aligned}
\gcd_m(P,\widehat\delta)&=m^2+(\beta-6)\varepsilon^2,\\
\operatorname{Res}_m\left(
\frac{P}{\gcd_m(P,\widehat\delta)},
\frac{\widehat\delta}{\gcd_m(P,\widehat\delta)}\right)
&=(-2\varepsilon)(\varepsilon)=-2\varepsilon^2.
\end{aligned}
\]

The actual control endpoints satisfy

\[
P(-\varepsilon,\beta)=-2(\beta-5)\varepsilon^4<0,
\qquad
P(\varepsilon,\beta)=4(\beta-5)\varepsilon^4>0.
\]

At `beta=7`, both determinant factors are positive throughout the cap:

\[
m^2+\varepsilon^2\ge\varepsilon^2>0,
\qquad m+2\varepsilon\ge\varepsilon>0.
\]

At `beta=6` the original numerator and determinant have respective
orders three and two at zero. Their regular quotient is

\[
\frac{P(m,6)}{\widehat\delta(m,6)}
=\frac{m(m+3\varepsilon)}{m+2\varepsilon},
\qquad
\lim_{m\to0,\,\widehat\delta(m,6)\ne0}
\frac{P(m,6)}{\widehat\delta(m,6)}=0.
\]

This gives explicit original regular witnesses. For `N>=36`, the rational
mass `m_N=epsilon/N^2` obeys

\[
\widehat\delta(m_N,6)=
\frac{\varepsilon^3(1+2N^2)}{N^6}>0,
\qquad
0<\frac{P(m_N,6)}{\widehat\delta(m_N,6)}
=\frac{\varepsilon(1+3N^2)}{N^2(1+2N^2)}
<\frac{3\varepsilon}{2N^2}<\frac1{N^2}.
\]

The strict comparison follows by subtracting the quotient from `3m/2`:

\[
\frac32m-\frac{m(m+3\varepsilon)}{m+2\varepsilon}
=\frac{m^2}{2(m+2\varepsilon)}>0\qquad(m>0).
\]

These are witnesses for the control polynomial only. They are not proposed
physical Wilson masses. The calculation shows why a persistent common
factor need not invalidate the permitted nearby regular residual route.

## 2. An isolated exceptional coupling can obstruct tuning

Take the theorem's exact control

\[
P=m(m+2\varepsilon),\qquad
\widehat\delta=m+\beta-6.
\]

Then

\[
\begin{aligned}
P(-\varepsilon)&=-\varepsilon^2,&
P(\varepsilon)&=3\varepsilon^2,\\
\gcd_m(P,\widehat\delta)&=1,&
\operatorname{Res}_m(P,\widehat\delta)
&=(6-\beta)(6-\beta+2\varepsilon).
\end{aligned}
\]

At `beta=7` the determinant is positive on the cap. At the exceptional
value `beta=6`, for every regular cap mass,

\[
\frac{P(m,6)}{\widehat\delta(m,6)}
=m+2\varepsilon\ge\varepsilon>0.
\]

Thus the reduced resultant's discrete exceptions cannot be ignored when
a coupling is independently prescribed.

## 3. Why connected strict signs cannot be omitted from this criterion

For `5<=beta<=9`, take

\[
\begin{aligned}
\widehat\delta&=
\left(m-\frac{\varepsilon(\beta-5)}2\right)
(m+2\varepsilon)(m-3\varepsilon),\\
P&=\widehat\delta
\left(m-\frac{\varepsilon(9-\beta)}2\right).
\end{aligned}
\]

Exact endpoint multiplication gives

\[
P(-\varepsilon,\beta)=
\varepsilon^4(\beta-3)(\beta-11)<0,
\qquad
P(\varepsilon,\beta)=
\frac32\varepsilon^4(\beta-7)^2.
\]

Both ends of the parameter interval therefore have the required strict
endpoint signs. At the seed `beta=9`, the determinant has no cap root
and is positive there; at the target `beta=5`, the regular quotient is

\[
\frac{P(m,5)}{\widehat\delta(m,5)}=m-2\varepsilon\le-\varepsilon.
\]

The connecting value `beta=7` has `P(epsilon,7)=0`. The generic common
divisor is the entire determinant, and its endpoint product is

\[
\widehat\delta(-\varepsilon,\beta)
\widehat\delta(\varepsilon,\beta)
=6\varepsilon^6(\beta-3)(\beta-7).
\]

Its sign changes between the seed and target. Strict endpoint signs only
at a target and a seed do not imply the theorem's connected sign condition.

## 4. Degree scope and replay

For `3|N`, `N>=36`, multiplying the two polynomials of control 1 or 3 by

\[
(1+m^2)^{6N^4-N/3-2}
\]

gives exactly the inherited degrees `12N^4-2N/3` and
`12N^4-2N/3-1`. For control 2 the corresponding exponent is
`6N^4-N/3-1`. These factors are positive at every real mass and preserve
all displayed real ratios, signs and failures. Positive leading
coefficients and the physical degrees alone therefore do not remove
the qualifications above. No assertion identifies their remaining
coefficients with the Wilson integral.

Run the exact finite replay:

```sh
python3 -I -B existence/verify_coexistence_controls.py
```

It checks three algebraic control groups. It neither tests the analytic
proof by sampling nor evaluates any physical endpoint integral.
