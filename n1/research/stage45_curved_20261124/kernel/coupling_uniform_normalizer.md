# A coupling-uniform complex chart for the actual normalized compact kernel

24 November 2026, America/Los_Angeles. Human operator: Li Botao. Author:
ChatGPT, GPT-6 Astra Pro, coordinating/kernel agent. Issue 99, task
`stage45-curved-20261124`; Wilson–Majorana C15 component. Exact repository
input: `22fc7463f74da9aeb68d1882bbc27232365b4a8d`.

This is a theorem about each original normalized compact gauge kernel and
all its Taylor coefficients. Its complex radius is independent of every
positive coupling and of lattice volume. It does not assert that a complete
signed gauge-history integral is zero-free on this radius.

## 1. Preserve the actual denominator

Use the original notation of
[the 81-path kernel](../../stage35_followup_20261124/gauge/averaged_compact_block.md)
and [the exact grouped scalar potential](../../stage45_energy_rough_20261124/background/fixed_group_scalar_precision.md),
equations (1)–(3). At one coarse edge, \(M\) is the arithmetic matrix average
of all 81 fine transports, \(t^2=\det M\), and

\[
 q=\frac12\operatorname{Tr}(\bar U^{-1}M),\qquad
 Z(h)=\int_{SU(2)}\exp\!\left[\frac h2\operatorname{Tr}V\right]dV,
 \qquad \int dV=1.
 \tag{1}
\]

The complete scalar potential, with the same sign and normalization, is

\[
 V_g=4(1-q)+g^2\left[\log Z(4t/g^2)-\log Z(4/g^2)\right],
 \qquad g>0.
 \tag{2}
\]

For real compact links \(M\) is a quaternion matrix and \(0\le t\le1\).
No path average is replaced by a unitary matrix. A polar factor is used
only below to prove a matrix norm inequality, never to change the kernel.

The unit-mass Haar formula and its complete power series are

\[
 \begin{aligned}
 Z(h)
 &=\frac2\pi\int_{-1}^{1}e^{hx}\sqrt{1-x^2}\,dx\\
 &=\sum_{n=0}^{\infty}\frac{h^{2n}}{4^n n!(n+1)!}
 =\frac{2I_1(h)}h,\qquad Z(0)=1 .
 \end{aligned}
 \tag{3}
\]

Here \(I_1\) is the modified Bessel function of order one, specified by
the displayed series. In particular (3) is entire in \(h^2\), including
the zero-average configuration. It is also the analytic continuation of
the original group integral for a general complex \(2\times2\) matrix

\[
 \int_{SU(2)}e^{(2/g^2)\operatorname{Tr}(V^{-1}M)}dV
 =Z(4\sqrt{\det M}/g^2).
 \tag{4}
\]

For real quaternion \(M=tU\), (4) follows by Haar invariance. Both sides
are entire in the four complex quaternion coefficients; equality on all
real quaternion matrices extends by the one-variable identity theorem
in each coefficient. This proves (4) without imposing a complex polar
decomposition. The square-root sign in (4) is immaterial by (3).

## 2. The complex zero-free domain and every derivative

Let \(j_{1,n}>0\) be the positive zeros of the ordinary Bessel function

\[
 J_1(z)=\sum_{r=0}^{\infty}
       \frac{(-1)^r(z/2)^{2r+1}}{r!(r+1)!}.
\]

The only imported special-function theorem is its convergent product,
[NIST DLMF 10.21.15](https://dlmf.nist.gov/10.21.E15), together with
the real-zero statement for order one in
[DLMF 10.21(i)](https://dlmf.nist.gov/10.21#i). Substituting \(z=ih\)
and using the two displayed series gives

\[
 \begin{aligned}
 Z(h)&=\prod_{n=1}^{\infty}\left(1+\frac{h^2}{j_{1,n}^2}\right),\\
 Z(4t/g^2)&=\prod_{n=1}^{\infty}
       \left(1+\frac{16t^2}{g^4j_{1,n}^2}\right).
 \end{aligned}
 \tag{5}
\]

The product converges locally uniformly. Its zeros in the determinant
variable are precisely

\[
             t^2=-\frac{g^4j_{1,n}^2}{16},\qquad n\ge1.
 \tag{6}
\]

Consequently the original denominator is nonzero on

\[
                         \operatorname{Re}\det M>0.
 \tag{7}
\]

The branch of its logarithm real on \(t^2>0\) is single valued there.
For every integer \(r\ge1\), differentiation of the locally uniformly
convergent product gives the complete formula

\[
 \frac{\partial^r}{\partial(t^2)^r}
        \left[g^2\log Z(4t/g^2)\right]
 =(-1)^{r-1}(r-1)!g^2
       \sum_{n=1}^{\infty}
       \frac1{(t^2+g^4j_{1,n}^2/16)^r}.
 \tag{8}
\]

For real \(t>0\), direct differentiation of the unchanged Haar integral
in (3) gives

\[
 \begin{aligned}
 0<&\;g^2\sum_{n=1}^{\infty}
                 \frac1{t^2+g^4j_{1,n}^2/16}\\
 =&\;\frac2t\,
    \frac{\displaystyle\int_{-1}^{1}x e^{4tx/g^2}\sqrt{1-x^2}\,dx}
         {\displaystyle\int_{-1}^{1}e^{4tx/g^2}\sqrt{1-x^2}\,dx}
 \le\frac2t .
 \end{aligned}
 \tag{9}
\]

Positivity follows by pairing \(x\) and \(-x\); the upper bound uses
\(x\le1\) under the positive normalized density. Applying (9) at
the positive real number \(\sqrt{\operatorname{Re}t^2}\) to every
term of (8) proves

\[
 \boxed{
 \left|\frac{\partial^r}{\partial(t^2)^r}
        \left[g^2\log Z(4t/g^2)\right]\right|
 \le\frac{2(r-1)!}
            {(\operatorname{Re}t^2)^{r-1/2}} .}
 \tag{10}
\]

There is no restriction on \(g>0\). Neither the number of lattice
links nor an omitted remainder enters this estimate.

## 3. A complete coefficient majorant

Fix a real \(t_0>0\), and use \(w\) only as the displacement of its
determinant, so that \(t^2=t_0^2+w\). The entire local expansion is

\[
 \begin{aligned}
 &g^2\log Z(4\sqrt{t_0^2+w}/g^2)-g^2\log Z(4t_0/g^2)\\
 &\quad=\sum_{r=1}^{\infty}\frac{(-1)^{r-1}g^2}{r}
       \left[\sum_{n=1}^{\infty}
        (t_0^2+g^4j_{1,n}^2/16)^{-r}\right]w^r .
 \end{aligned}
 \tag{11}
\]

All bracketed coefficients are positive. Thus, for any
\(0\le R<t_0^2\), the sum of absolute coefficients of (11), weighted
by \(R^r\), is exactly

\[
 \begin{aligned}
 &g^2\log Z(4t_0/g^2)
       -g^2\log Z(4\sqrt{t_0^2-R}/g^2)\\
 &\quad=\int_{t_0^2-R}^{t_0^2}
           g^2\sum_{n=1}^{\infty}
               \frac{ds}{s+g^4j_{1,n}^2/16}\\
 &\quad\le4\left[t_0-\sqrt{t_0^2-R}\right].
 \end{aligned}
 \tag{12}
\]

The same bound applies after substitution of any matrix- or
link-coordinate power series whose scalar determinant displacement
has absolute coefficient sum at most \(R\). This is the usual
coefficientwise triangle inequality and the submultiplicativity of
absolute coefficient sums; it leaves all degrees present.

For a real quaternion matrix \(M_0=t_0U_0\) and an arbitrary complex
matrix increment, the exact two-dimensional determinant identity is

\[
 \det(M_0+\delta M)-t_0^2
 =t_0\operatorname{Tr}(U_0^{-1}\delta M)+\det\delta M.
 \tag{13}
\]

Use the original fundamental operator norm. If the absolute sum of
the matrix coefficients of \(\delta M\), weighted by the chosen
radii and measured in that norm, is at most \(\rho\), then the
determinant displacement in (13) has coefficient sum at most

\[
                              2t_0\rho+\rho^2.
 \tag{14}
\]

For completeness, the polarized determinant is
\(\frac12\operatorname{Tr}(\operatorname{adj}A\,B)\).
For \(2\times2\) matrices its absolute value is at most
\(\|A\|\|B\|\), because
\(\|\operatorname{adj}A\|=\|A\|\).
Applying this to every pair of matrix coefficients proves the
quadratic term in (14), rather than replacing a coefficient norm
by a pointwise norm. In particular \(\rho\le t_0/4\) gives

\[
                \operatorname{Re}\det(M_0+\delta M)
                      \ge\frac7{16}t_0^2>0.
 \tag{15}
\]

## 4. Apply the bound to all original paths and all link coordinates

Let every base fine and coarse link be real and compact, with the
arithmetic average at the coarse edge satisfying \(t_0\ge1/2\).
Keep all three original Pauli coordinates on every varied link:

\[
        U_e=U_{0,e}\exp(iu_e^a\sigma^a/2).
 \tag{16}
\]

In this equation the sum over the three Pauli generators is the
source's original Lie-algebra coordinate, not a restriction on the
gauge field. The coefficient norm used here is the sum of the
operator norms of every Taylor coefficient, multiplied by the
corresponding product of coordinate radii. The radii may vary by
link and color, provided that on each link their half-sum is at
most \(1/180\). In particular each of the three coordinate radii
can be \(1/270\).

The complete matrix exponential in (16) then has coefficient sum
at most \(e^{1/180}\). The same statement holds for its inverse.
A root path with offset \(r\in\{0,1,2\}^4\) has length

\[
                        3+2\sum_{\nu=1}^4r_\nu\le19.
 \tag{17}
\]

Every occurrence is counted, including repeated links, temporal
seams, reverse paths and coincidences on small periodic lattices.
The scalar trace word also contains the inverse coarse link, so
its length is at most 20. Taking the arithmetic mean of all 81
paths and using \(e^x\le(1-x)^{-1}\) for \(0\le x<1\) gives

\[
 \begin{aligned}
 \|M-M_0\|_{\text{absolute coefficients}}
   &\le e^{19/180}-1\le\frac{19}{161}<\frac18,\\
 \|q-q_0\|_{\text{absolute coefficients}}
   &\le e^{20/180}-1\le\frac18 .
 \end{aligned}
 \tag{18}
\]

Formula (14) now gives the full determinant-displacement
coefficient budget and its strict positive margin:

\[
 R=\frac{t_0}{4}+\frac1{64},\qquad
 t_0^2-R\ge\frac7{64},\qquad \frac12\le t_0\le1.
 \tag{19}
\]

Using (12) for the denominator and (18) for the numerator in the
actual potential (2),

\[
 \begin{aligned}
 \|V_g-V_g(U_0,\bar U_0)\|_{\text{absolute coefficients}}
 &\le\frac12+
       4\left[t_0-\sqrt{t_0^2-t_0/4-1/64}\right]\\
 &\le\frac{5-\sqrt7}{2}<\frac32 .
 \end{aligned}
 \tag{20}
\]

For the second inequality, the derivative of the square-bracketed
quantity is negative for \(t_0\ge1/2\):

\[
 (2t_0-1/4)^2
       -4(t_0^2-t_0/4-1/64)=\frac18>0.
 \tag{21}
\]

Its maximum therefore occurs at \(t_0=1/2\). No expansion in the
coupling was used. All Taylor degrees, all noncommuting path
products, every color direction and the exact normalization
denominator occur in (20).

If the source uses rescaled fields \(u=gA\), the statement is
unchanged after substituting \(u=gA\): each \(A\)-coordinate
radius is \(1/(270g)\). This is solely a conversion of the
specified local analytic norm, not an asserted physical next
source radius or a statement about the entire signed marginal.

## 5. Use in a grouped history and exact limitations

Every original history factor satisfies (20) separately on its
stated real base domain. The same fixed local angular radius can
be used for all of them and for unequal positive couplings.
To express the summed scalar action in \(g_{\max}^{-2}\) units,
each factor keeps its exact multiplier \(g_{\max}^2/g_i^2\), as
in the input grouped theorem. Locality comes from the original
path supports. No sum over all lattice sites is hidden in a
single-edge constant.

The theorem supplies a full-degree coefficient estimate missing
from a bound obtained solely by comparing the integral to its
real value with an exponent \(\|\delta M\|/g^2\). The latter
sufficient comparison can require a shrinking radius even
though the actual denominator has the larger domain (7).

The bounded scalar is \(V_g\), with its displayed coupling factor.
The logarithm of the normalized density contains \(V_g/g^2\).
Its nonconstant coefficient norm therefore has the corresponding
\(g^{-2}\) bound; the theorem does not make that norm uniform as
\(g\) tends to zero. Its complex zero-free radius remains uniform.

The domain \(t_0\ge1/2\) is an explicit good-field condition.
Configurations with smaller or zero path average remain in the
full compact integration; this chart does not cover them.
Equation (20) does not show that their physical inserted
amplitudes are small. It does not prove a zero-free full signed
Pfaffian marginal, a nonlinear stationary map, its accumulated
compensator bound, the critical mass trajectory, or the
renormalized physical composite hierarchy. These require their
own same-measure estimates. No B08, C14 or C15 completion is
inferred from this component.

## 6. Verification scope

`verify_coupling_uniform_normalizer.py` checks exact rational
Haar/Bessel coefficient identities, the logarithmic differential
equation and positive Rayleigh-sum recurrence through the stated
finite degree, the full 324 original oriented root paths and
their numerator lengths, the determinant polarization identity,
and every displayed rational radius/majorant constant. These
checks test finite algebra. The all-degree and all-coupling
claims are the analytic proof (3)–(21), with the explicitly
cited convergent Bessel product as its external input.
