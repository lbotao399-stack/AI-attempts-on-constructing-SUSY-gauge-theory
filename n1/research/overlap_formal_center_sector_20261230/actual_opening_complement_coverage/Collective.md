# Two collective endpoints with the full physical cost

This result complements the bounded-cluster obstruction. In the
setting of [Rough](Rough.md), with the **same** $\beta$, $w$, $N$,
$g_0$, Haar law and Majorana orientation, the actual configurations
of (R1) admit two collective maps obeying, for $j=1,2$,
$$
 \boxed{\quad
 \sum_{\pm} g_0(E_\pm)c_0(E_\pm)
          \ge e^{cN^2} g_0(U) H_j(U),\qquad
 \int_{\mathcal R} H_j\,d\mu_0\le 2 e^{-cN^2}z_0 .
 \quad}                                                           \tag{K1}
$$
In fact (K1) holds throughout the **larger** set with (R1)
replaced by $r_N=\kappa_1/N$ for small fixed $\kappa_1>0$,
including rank changes. The conclusion needs no AP pressure
estimate. Each map changes $4V$ links. There is no use of a
covariance on a kernel. This is an endpoint comparison, independent
of the much smaller volume bound in (R12). We first give a
criterion that applies beyond either neighborhood.

## 1. The maps and a sufficient finite-volume test

Prescribe any fixed tree-link values (depending on the cutoff).
Pass to that based tree frame, multiply every positive link on
the right by $h_t=\exp(-it\sigma_3/2)$ and undo the frame change.
Call the image $U(t)$, and denote by $D(t)$ its half-overlap
in the fixed starting frame. The frame stays fixed along the path.
Each map at fixed $t$ is a global Haar-preserving bijection.
Indeed the input decomposes into the based site gauges and the
other link variables in tree frame. These variables have independent
probability Haar by solving along the tree (successive translated
or inverted Haar coordinates), then conditioning on the tree.
The output has the same site gauges with respect to the **new**
prescribed tree values, and fixed right translations on the other
variables. Thus its coordinates again have product Haar, and the
inverse uses the new tree prescription. This argument makes no
invariance assertion about the weighted law. One may also use a
fixed frame throughout with no tree reduction.

Fix $\delta>0$ and put $T=\delta/N$, $E_\pm=U(\pm T)$.
Use complex singular slots with full multiplicity $d_i(t)$ in
increasing order in this note, so $H_j$ skips $2j$ slots then
takes the square root of the product. Suppose a sequence of
measurable sets obeys the following **uniform** conditions.

1. All starter face chords are in a fixed small interior collar
   around identity with smooth positive bump correlation on a
   larger collar. The mean squared link chord to identity in
   the chosen frame is $o(1)$. For a fixed $\gamma>0$ the scalar
   curvature test is
   $$
       (\log g_0(U(t)))''|_{t=0}\ge 2\gamma V .                    \tag{K2}
   $$
   It is a sum of derivatives of explicit four-link functions.
   Only the start is tested. Uniformly $|(\log g_0)'''|
   \le C(1+\beta)V$ on the segment by smoothness and bounded
   link derivatives. Consequently the second derivative is
   $\ge\gamma V$ throughout it.
2. Let $C_D$ bound $\|D'(t)\|$ on the segment. Take a fixed
   $K>2 C_D\delta$. With $k=\#\{i:d_i(0)\le K/N\}$ require
   $k=o(V)$ and
   $$
     \lim_{\lambda\downarrow0}\limsup_{N\to\infty}
       \sup_U \frac1V\sum_{K/N<d_i(0)\le\lambda}d_i(0)^{-2}=0.     \tag{K3}
   $$
   A sufficient check for the latter is a starter count above
   $K/N$ through $r$ bounded by $C V r^{2+\eta}$ for some fixed
   $\eta>0$, by summing dyadic shells. We will verify it with
   $\eta=2$ on the enlarged set.
3. On just the first $k$ endpoint slots require
   $$
      L=\sum_{\pm}\sum_{i\le k}
                  \log_+\!\frac{K/N}{d_i(\pm T)}
                    \le \tfrac12\gamma V T^2.                     \tag{K4}
   $$
   A zero in this list costs infinity. A uniform endpoint gap
   $\ge c/N$ suffices if $k=o(N^2)$. The starter can be singular.

The constant $C_D$ can be taken uniform from the mass-one
Wilson gap by differentiating L (L2)'s sign formula. The same
bounds hold for the second derivative, since the terms have
two or three resolvents, each bounded by $(1/2+t_{\rm res}^2)^{-1/2}$
at integration variable $t_{\rm res}$, and the differentiated
Wilson stencils have bounded operator norm. Choose the larger
collar inside the represented admissibility range. The physical
AP seams are present throughout.

## 2. The extensive term of the hard Hessian vanishes

Let $J$ be the fixed orthogonal complement of the first $k$
starter slots, a reducing space for $D(0)$ by normality. Write
$Y(t)=J D(t)J|_J$ using projection notation. Its singular values
are bounded below by $d_{k+i}(0)/2$ by Weyl comparison.
In particular the inverses exist throughout the segment. We claim
$$
     \sup_{U,|t|\le T}\frac1V
        \left|\frac{d^2}{dt^2}\log|\det Y(t)|\right|=o(1).        \tag{K5}
$$

Here are the details since an $O(V)$ Hessian could destroy the
gain. Extend $Y$ and $S=Y^{-1}$ by zero on $1-J$. Write
$|A|_2=V^{-1/2}\|A\|_{\rm HS}$. The normalized trace formula gives
$$
       V^{-1}\operatorname{Re}\operatorname{tr}
             (S Y''-S Y' S Y') .                                   \tag{K6}
$$
By (K3) we have $|S|_2=O(1)$ uniformly for large $N$, and the
part of $S$ from singular values of $Y$ below $\rho$ has
$\limsup |\,\cdot\,|_2$ tending to zero as $\rho\downarrow0$.
Indeed the corresponding starter values are below $2\rho$ and
each inverse costs at most twice the matching starter inverse.
Replace the inverse by a continuous cutoff $S_\rho=f_\rho(Y^*Y)Y^*$
where $0\le x f_\rho(x)\le1$, $f_\rho(x)=0$ for $x\le\rho^2/4$
and $f_\rho(x)=1/x$ for $x\ge\rho^2$. The error in (K6)
vanishes in this iterated limit by trace Cauchy–Schwarz and
the uniform operator bounds on $Y',Y''$.

For fixed $\rho$ we can now replace $Y,Y',Y''$ by the full
free matrices $D_{\rm f}(0),D_{\rm f}'(0),D_{\rm f}''(0)$, where
the free path has all links $h_t$. For each matrix the cost in
$|\,\cdot\,|_2$ is $o(1)$. In detail, compression costs $O(\sqrt{k/V})$
by rank and uniform norms. For the Wilson matrices through derivative
order two, use the mean squared link estimate, the bounded smooth
adjoint representation, $t=o(1)$ and bounded stencil incidence.
For the sign and its derivatives use the same resolvent identity
and integral bounds as above, placing the one difference factor
in $|\,\cdot\,|_2$ and all others in operator norm. Passing through
the continuous cutoff follows by uniform polynomial approximation
on $[0,1]$ and telescoping each fixed product. Trace Cauchy–Schwarz
then justifies the replacement in (K6).

At fixed cutoff the free normalized trace tends to a momentum
integral by the AP Riemann sum. Removing the cutoff in that
integral is legitimate since the singularity of the inverse
is $O(1/|p|)$ at the origin, integrable even after squaring
in dimension four. The resulting expression is zero. Indeed
each charged block translates all four momentum coordinates by
$\pm t$, while the neutral block is constant. Thus the integrand
off zero is a sum of second directional derivatives of the
periodic free log absolute determinant. Integrate off the ball
of radius $r$ and pass to zero. The boundary term is
$O(r^3/r)$ by the inverse bound and bounded first derivatives.
This proves (K5), uniformly in the stated class. The cutoff here
is a device for convergence of matrix traces and is never a
replacement weight.

## 3. Keeping every hard factor and all low competitors

The norm of the exterior power of order $12V-k$ bounds the
absolute determinant of the compression by the product of the
largest $12V-k$ endpoint singular values. At zero the compression
is exactly the hard restriction. Consequently
$$
 \begin{aligned}
 c_0(E_\pm)&\ge |\det Y(\pm T)|^{1/2}
                      \left(\prod_{i\le k}d_i(\pm T)\right)^{1/2},\\
 H_j(U)&\le |\det Y(0)|^{1/2}(K/N)^{k/2-j}.                       \tag{K7}
 \end{aligned}
$$
The second line uses the upper bound on the remaining low slots
if $k\ge2j$, and the lower bound on the extra removed hard slots
if $k<2j$. The first line uses the original positive orientation
$c_0=|\det D|^{1/2}$. Neither line requires a starter inverse.
The endpoint list in (K4) includes **all** competitors entering
the first $k$ slots regardless of which singular lines moved.

Apply the symmetric Taylor bound to
$\log g_0(U(t))+\tfrac12\log|\det Y(t)|$.
Its two endpoint values average at least
$(\gamma-o(1))VT^2/2$ above its central value by (K2),(K5).
By the geometric mean and (K7),
$$
 \begin{split}
 \max_\pm g_0(E_\pm)c_0(E_\pm)
 &\ge g_0(U) H_j(U) (K/N)^j
      \exp\big[(\gamma-o(1))VT^2/2-L/4\big]\\
 &\ge e^{cN^2}g_0(U)H_j(U).                                        \tag{K8}
 \end{split}
$$
The last line uses (K4) and $VT^2=\delta^2 N^2$.
Use the sum of the two images for an upper bound on the maximum
and integrate by the two global Haar maps. This proves (K1) on
any starter set satisfying the test, even if the sign chosen by
the maximum depends on the whole configuration. The cost is two,
with no packing assumption. A union over $e^{o(N^2)}$ prescribed
frames with uniform constants still gives exponential payment.
Any further multiplicity needs its own estimate.

## 4. Verification on the enlarged curved neighborhood

Use the tree of (R1) and its prescribed reference links.
In the tree frame require the nontree chords to $R$ to be
$<\kappa_1/N$. All links then converge uniformly to identity,
and every face stays in the interior collar. For (K2), set
$\lambda=A_0/\sqrt\beta$, $\alpha=(\pi+\theta)/N$. At the exact
reference the sum of the six squared face chords at **each** site is
$$
       (2+\cos(\alpha+t))(5-4\cos\lambda-\cos^2\lambda).           \tag{K9}
$$
Indeed write $a_\mu$ for the first factor of (B1) at that site.
Cyclically the plaquette reads $K_0 h K_0 h^{-1}$ with
$K_0=a_\nu^{-1}a_\mu$ and $h=h_{\alpha+t}$. For quaternion vector
part $v$ of $K_0$ its squared chord is
$4(|v_\parallel|^2+\cos^2((\alpha+t)/2)|v_\perp|^2)$ with
parallel direction 3. With $s=\sin(\lambda/2), c=\cos(\lambda/2)$
the sum of $|v|^2$ over pairs is $3s^2+3(1-c^4)$ by the two
types of pairs. The sums of the three component squares are equal
by permutations of the axes, giving (K9). The sign convention is
checked in [rough_checks.py](rough_checks.py).

The second derivative of the log Wilson exponential per site
at zero is therefore
$\tfrac12\beta\cos\alpha(5-4\cos\lambda-\cos^2\lambda)
\to\tfrac32 A_0^2$. The smooth log bump correlation contributes
$O(\lambda^2)$, since the face and its first two derivatives
differ from the constant identity path by $O(\lambda)$ and the
gradient vanishes at the maximum. The error in the combined
second derivative per site under the indicated perturbation is
$O((1+\beta)\kappa_1/N)=o(1)$ by smoothness. This proves (K2)
for example with $\gamma=A_0^2/2$.

Finally choose a fixed sufficiently small $\delta>0$, then
fixed $K>\max(1,2C_D\delta)$ and $\kappa_1>0$ sufficiently
small compared with $\delta$. The comparison (B4) also applies
at both endpoints. Replace $\theta$ by $\theta\pm\delta$ in
the flat momenta. Each of the two resonant four-spin blocks now
has height $\gtrsim\delta/N$, by the linear flat bound, with
an $O(\epsilon^2/N)$ comparison error at these waves. The remaining
slots have the same $c/N$ gap with possibly smaller $c$.
The enlarged perturbation costs $O(\kappa_1/N)$ at each endpoint
and the start by (R4). Thus both endpoints are gapped by
$c(\delta)/N$ throughout the enlarged set. At the start the
count through $r\ge K/N$ is at most $C V r^4$. Use the AP shell
count in (B7) for heights through $r+C\kappa_1/N$, and absorb
the eight exceptional slots in $C V r^4$. In particular $k=O(1)$,
(K3) holds and (K4) costs only $O(1)$. All conditions of (K1)
are verified on a positive Haar open set outside T (T13) for
$A_0>2c_\eta$. This payment is valid even with an extra restriction
$s\le w$ or any other measurable starter restriction.

For comparison, on the smaller set (R1) there is a more precise
raw size than (R11). With $p_{\rm AP}$ as in (B8), $M=3V+1$,
$$
 \log\frac{w^j\int_{\mathcal R}H_j\,d\mu_0}
                {W_*^{6V}p_{\rm AP}}
      =M\log\frac{2r_N^3}{3\pi}-\tfrac92 A_0^2 V+O(V/\beta).
                                                                    \tag{K10}
$$
Indeed (K9) gives $9\lambda^2+O(\lambda^4+\lambda^2/N^2)$.
The collar logarithm relative to identity costs $O(V/\beta)$.
Gauge perturbations cost at most $O(V\beta r_N)$, absorbed in
this error. By (B7) and Cauchy–Schwarz the sum of inverse hard
heights at the reference is $O(V)$. Hence (R4),(R5) give a
hard log change $O(Vr_N)$ from the reference. Use (B8) and
absorb logarithms of the soft factors and $w^j$ by (R5).
Haar chord ball volume is $2r_N^3/(3\pi)$ times $1+O(r_N^2)$.
The low condition is automatic here for large $N$.

## 5. Scope

The criterion uses the gauge curvature along a **specified collective
direction**, a hard tail bound and an endpoint low-list test, each
verified above on actual fields. These are not proved typical.
Subtract any region satisfying (K1) before testing [Payment](Payment.md)
(P9). On the rest we have neither a global sign for (K2) nor
(K3)–(K4), and the log argument cannot use a persistent endpoint kernel.
The argument respects the hard Majorana square root, and pays for
both scalar deletions. Translation of this payment to other
source degrees, divided quantities or a continuum limit would
require additional results.
