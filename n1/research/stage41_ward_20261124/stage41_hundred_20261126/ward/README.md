# N=42 original Ward root: exact location and enlarged source intake

**26 November 2026.** Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, agent `ward_audit`. Bounded continuation of
[Issue 104](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104).
No construction score changes.

The new results are an exact leading-root interval of width \(10^{-17}\),
stronger full-cap leading bounds, and a larger sufficient domain for the
**original integrated signed source coefficients**. The largest displayed
domain allows errors \(40\) in the two scaled \(c\) channels, \(1/5\) in
the four scaled \(\tau,s\) channels, and \(1000\) in only the latter four
mass derivatives. It requires no estimate of the two \(c\) mass derivatives.
These are \(800\), \(4\), and \(1000\) times the corresponding tolerances in
the preceding certificate. A physical supplier must still prove these
errors. No named positive coupling or running-coupling trajectory is
certified here.

## 1. Immutable inputs and unchanged physical convention

The original full-probe formulas and fixed-period convergence theorem are
[PR81 at `43e9be57`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md).
Guo Shaoyang supplied the explicit \(N=42\) bracket and the outward program
in [PR163, B08](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6a83c0ae51bc764084a36d3e99eaeb08378e8759/n1/research/shaoyang-verified-evidence-20261126/B08/README.md).
The unchanged analytic derivative formula is from
[PR164 at `b821052b`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b821052b7fdfa08f2d743ae25e694efef1b0e5fa/n1/research/stage41_ward_20261124/guo_n42_uniqueness/README.md).
Its evaluator is reused with its return extended to expose all six channel
values and all six derivatives.

Keep \(N=42\), \(t=14\), and \(|m|\le1/2592\). The original compact links,
full adjoint Majorana field, thermal temporal seam, full clover probe
\(\chi\), currents \(S_0,T_0\), both original scalar contractions, contact
terms, and oriented Pfaffian normalization are unchanged. The six leading
scaled channels and their determinants retain Guo's notation:

\[
c_i^*=\lim_{g\downarrow0}\frac{N^4c_i}{g^2},\qquad
(\tau_i^*,s_i^*)=\lim_{g\downarrow0}\frac{N^5(\tau_i,s_i)}{g^2},
\]
\[
D^*=c_1^*\tau_2^*-c_2^*\tau_1^*,\qquad
H^*=s_2^*\tau_1^*-s_1^*\tau_2^*,\qquad
\lim_{g\downarrow0}\mathfrak m=\frac{H^*}{42D^*}.
\]

All \(42^3\) spatial momenta enter with exact signed-permutation
multiplicities. The temporal sum is the exact two-image pole sum.
The spatial zero contribution keeps all three electric \(-2/N\) and
all three magnetic \(1/N\) clover entries. The \(t-1,t+1\) expressions
remain separate before taking the centered difference. There is no
field truncation, source replacement, finite-difference derivative, or
background sampling.

## 2. Exact full-cap improvement and leading-root location

The outward evaluator proves the following rational strict bounds.
A prime is the full derivative in the original bare mass \(m\).

| Channel | Absolute value at \(m=0\) | Absolute derivative on the whole cap | Improved absolute value on the whole cap |
|---|---:|---:|---:|
| \(c_1^*\) | \(1/3000\) | \(50\) | \(1/50\) |
| \(c_2^*\) | \(423/10\) | \(65\) | \(43\) |
| \(\tau_1^*\) | \(194\) | \(806\) | \(195\) |
| \(\tau_2^*\) | \(1/4\) | \(1229\) | \(3/4\) |
| \(s_1^*\) | \(2\) | \(930\) | \(5/2\) |
| \(s_2^*\) | \(1/2\) | \(2098\) | \(4/3\) |

Every last-column entry follows by adding the second-column entry
to the third-column entry divided by \(2592\). Keeping that sum before
rounding gives the stronger combined bound

\[
|\tau_1^*|+|\tau_2^*|+|s_1^*|+|s_2^*|
<
\frac{787}{4}+\frac{5063}{2592}<199.
\tag{1}
\]

The zero-mass evaluation also gives
\(\tau_1^*(0)<-387/2\). Therefore

\[
\tau_1^*(m)<-\frac{387}{2}+\frac{806}{2592}<-193.
\]

The whole-cap interval gives \((s_2^*)'<-1491\). Differentiating the
unchanged numerator and using the preceding bounds now improves the
previous \(245908\) floor:

\[
\begin{aligned}
(H^*)'
&=(s_2^*)'\tau_1^*+s_2^*(\tau_1^*)'
  -(s_1^*)'\tau_2^*-s_1^*(\tau_2^*)'\\
&>1491\cdot193-\frac43\,806-\frac34\,930-\frac52\,1229\\
&=\frac{848755}{3}.
\end{aligned}
\tag{2}
\]

Likewise \(8172<D^*(0)<8173\) and \(|(D^*)'|<47809\) imply

\[
\boxed{8153<D^*(m)<8192.}
\tag{3}
\]

Guo's original faces are independently replayed:
\(H^*(-1/2592)<-41\) and \(H^*(0)>91\).
Thus the leading numerator has one and only one zero on the whole cap.
At the exact rational mass used by the new certificate,

\[
-\frac{23}{10^{13}}
<
H^*\!\left(-\frac{2652487715318}{10^{16}}\right)
<0.
\tag{4}
\]

The displacement from this mass to the unique leading zero is positive
and less than
\[
\frac{23}{10^{13}}\frac{3}{848755}<\frac1{10^{17}}.
\]
Consequently its exact location is

\[
\boxed{
-\frac{26524877153180}{10^{17}}
<
m
<
-\frac{26524877153179}{10^{17}},
\qquad H^*(m)=0.
}
\tag{5}
\]

The code uses a rational input and outward arithmetic to prove (4).
No decimal root estimate is used as evidence.

## 3. Larger sufficient input for the actual original Ward zero

For a fixed positive \(g\), compare the **actual integrated signed**
scaled channels \(N^4c_i/g^2,N^5\tau_i/g^2,N^5s_i/g^2\) with the leading
functions above. Require the following errors uniformly on the entire
original cap:

| Channels | Allowed value error | Allowed first mass-derivative error |
|---|---:|---:|
| Both \(c\) channels | \(40\) | No bound required |
| Both \(\tau\) channels | \(1/5\) | \(1000\) |
| Both \(s\) channels | \(1/5\) | \(1000\) |

These are errors after the original compact gauge and complete Grassmann
integrals, with the original contacts and sources. A value bound alone
does not imply the derivative bound.

The determinant error and its resulting interval are

\[
\begin{aligned}
|\Delta D^*|
&<
\left(195+\frac34\right)40
+\left(43+\frac1{50}\right)\frac15
+2\cdot40\cdot\frac15\\
&=\frac{1963651}{250},\\
\boxed{\frac{74599}{250}<D_{\rm actual}^*<
\frac{4011651}{250}.}
\end{aligned}
\tag{6}
\]

Here \(\Delta\) means the actual value minus the leading value; no new
physical source is introduced. For the numerator, (1) gives

\[
|\Delta H^*|<
\frac{199}{5}+\frac{2}{25}=\frac{997}{25}.
\tag{7}
\]

Its actual negative and positive faces are therefore, respectively,

\[
H_{\rm actual}^*(-1/2592)<-\frac{28}{25}<0,\qquad
H_{\rm actual}^*(0)>\frac{1278}{25}>0.
\tag{8}
\]

There are four differentiated products in \(H^*\).
Their leading undifferentiated absolute sum is less than \(199\);
their leading differentiated absolute sum is less than \(5063\).
The four error-product terms cost \(4(1/5)1000\). Hence

\[
\begin{aligned}
|(\Delta H^*)'|
&<199\cdot1000+\frac{5063}{5}+4\cdot\frac15\cdot1000
=\frac{1004063}{5},\\
(H_{\rm actual}^*)'
&>\frac{848755}{3}-\frac{1004063}{5}
=\frac{1231586}{15}>0.
\end{aligned}
\tag{9}
\]

Equations (6), (8), and (9) prove one unique simple original Ward zero
on the whole cap. At that zero the differentiated denominator term
vanishes because \(H_{\rm actual}^*=0\). Its original Ward-mass slope is

\[
\boxed{
\left.\partial_m\mathfrak m\right|_{\mathfrak m=0}
>
\frac{1231586/15}{42(4011651/250)}
=\frac{30789650}{252734013}>\frac19.
}
\tag{10}
\]

This proves a positive slope at the zero, not monotonicity of the
Ward quotient away from it. No \(c_i'\) estimate is used or inferred.

Smaller allowed \(c\)-value errors improve the slope without changing
the four \(\tau,s\) error requirements:

| Maximum \(c\)-value error | Strict determinant interval | Strict original slope at the zero |
|---:|---:|---:|
| \(1\) | \((3974123/500,\ 4198377/500)\) | \(61579300/264497751>1/5\) |
| \(10\) | \((772862/125,\ 1270263/125)\) | \(15394825/80026569>1/6\) |
| \(40\) | \((74599/250,\ 4011651/250)\) | \(30789650/252734013>1/9\) |

At the actual zero, (7) bounds the leading numerator. Equation (2)
then bounds its distance from the unique leading zero by

\[
\frac{997}{25}\frac{3}{848755}
=\frac{2991}{21218875}.
\]

Combining this with (5) and the original bracket proves

\[
\boxed{-\frac1{2592}<m_*(g)<-\frac1{8100}.}
\tag{11}
\]

There is also a concrete response bound. For any two real source families
that meet the same conditions, subtract their four \(\tau,s\) coefficients
at the second family's root. The sum of the four actual factors is
less than \(199+4/5=999/5\). Dividing by (9) proves that the change in
the root is at most

\[
\boxed{\frac{2997}{1231586}<\frac1{400}}
\tag{12}
\]

times the largest uniform change in one of those four scaled
coefficients. Changes in \(c_i\) enter the rank condition (6), but
not this numerator-zero response. If the physical source family is
differentiable in the original coupling, the same constant multiplies
the largest of its four absolute coupling derivatives at the root.
All such derivatives are derivatives of the full functional.

## 4. A supplier can use complete signed numerators directly

The [existing main-branch Ward identity, section 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage41_ward_20261124/mass/terminal_ward_root_stability.md)
already proves cancellation of the common physical vacuum factor,
including its mass derivative. That identity is inherited, not claimed
as a new result here.

Use exactly \(z_g,a_{j,g},z_0\) from
[Guo's complete remainder supplier](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6a83c0ae51bc764084a36d3e99eaeb08378e8759/n1/research/shaoyang-verified-evidence-20261126/B08/ward_finite_g_remainder.md):
\(z_g=Z_m/[g^{9(42^4-1)+6}\log(1/g)]\),
and \(a_{j,g}\) is the original signed insertion integral multiplied by
\(42^4\) for \(c_j\), or \(42^5\) for \(\tau_j,s_j\), and divided by
\(g^{9(42^4-1)+8}\log(1/g)\). Here \(0<g<1\).
The known leading vacuum factor is \(z_0=K_{42}P_m(1)>0\).
Complete Pfaffian minors, including singular backgrounds, define these
integrals.

An alternative sufficient test uses \(a_{j,g}/z_0\) in place of the six
actual scaled channels in section 3. This preserves the original Ward
mass exactly, since

\[
\begin{aligned}
\mathfrak m
&=\frac{(a_{s_2,g}/z_g)(a_{\tau_1,g}/z_g)
              -(a_{s_1,g}/z_g)(a_{\tau_2,g}/z_g)}
 {42[(a_{c_1,g}/z_g)(a_{\tau_2,g}/z_g)
              -(a_{c_2,g}/z_g)(a_{\tau_1,g}/z_g)]}\\
&=\frac{(a_{s_2,g}/z_0)(a_{\tau_1,g}/z_0)
              -(a_{s_1,g}/z_0)(a_{\tau_2,g}/z_0)}
 {42[(a_{c_1,g}/z_0)(a_{\tau_2,g}/z_0)
              -(a_{c_2,g}/z_0)(a_{\tau_1,g}/z_0)]}.
\end{aligned}
\tag{13}
\]

For this alternative, the four derivative errors are errors in the
**full** \(\partial_m(a_{j,g}/z_0)\); the mass derivative of \(z_0\)
must be included. The determinant intervals in (6) and the table then
refer to the six coefficients divided by \(z_0\). The actual physical
scaled determinant is their determinant multiplied by
\((z_0/z_g)^2\). It is nonzero, but a numerical lower bound for its
physical size would still require control of that factor.

Physical normalization is legitimate throughout the cap at every
positive coupling: the
[original thermal transfer theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md)
gives \(Z_m\ge(1+m)^{6\cdot42^4}Z_{\rm gauge}>0\).
Thus this **Ward-quotient-only** supplier needs neither
\(|z_g-z_0|/z_0\le1/8122\) nor a bound on \(\partial_m z_g\).
It does not bound the complete normalized source norm or its degree-zero
average-sign obligation. Those C14 requirements remain unchanged.

## 5. Reproduction, precise limit, and missing input

Run from this directory:

```sh
python -I -B -u verify_ward_intake.py --json certificate.json
```

The default precision is 40 decimal working digits. The evidence is
outward arithmetic followed by exact rational comparison, not a
precision heuristic. All binary interval endpoints in the certificate
are exported as exact rational fractions. SymPy checks the inherited
analytic differentiation identities; the final budgets are rational
arithmetic. `verification.log` records the successful run.

The vendored Guo source is unchanged:

| Input | Exact identity |
|---|---|
| Guo program Git blob | `9c7962c316e36d885f130d6bd80a36193ad1cb82` |
| Guo program SHA-256 | `2db5d2914dcf66a6be847b347bba0c76a53e8574011753a272a500797817095a` |
| Inherited PR164 derivative checker Git blob | `cb6e313f7d06dd0ba8201cb1a57244a0cedb466c` |
| Inherited PR164 derivative checker SHA-256 | `7ac659b1a669d87e3d0ad559e428ea1fd4af95f8841bdcbdd0206a34e9d1dee6` |

The analytic fixed-period \(C^1\) convergence imported by PR164 still
implies a unique simple physical root for all sufficiently small positive
bare couplings, with no numeric threshold. Finite compact integrals are
real analytic near every strictly positive coupling; their unique root
is therefore real analytic on any positive-coupling interval satisfying
the stated margins. No analytic extension through \(g=0\) is asserted.

The new finite-\(g\) input is now explicit: uniformly on the mass cap,
prove the six value inequalities and only the four \(\tau,s\) derivative
inequalities in section 3, using either one consistent physical
normalization or the common leading vacuum normalization in section 4.
The supplier must integrate the original compact source polynomials on
all central, regular-flat, and remaining regions. An action floor or
chart radius alone does not supply those signed source errors. None of
the numerical tests executes that finite-coupling integration. The
prescribed interacting trajectory, repeated locality/source membership,
and B08 acceptance remain open.
