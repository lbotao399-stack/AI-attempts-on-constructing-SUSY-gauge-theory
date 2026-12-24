# All physical rows in original vacuum units at the fitted mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input [profiles (1)–(3)](overlap_division_profiles_dec24.md)
through **ad5e41def45c4b76281ec479c2e75c9bc0bea760**,
[actual chain (1)–(5)](overlap_occupied_chain_dec24.md)
blob **c9c0d637e7553f0a75746d932f12cff6a0d4211e** and
[joint kernel (1)–(3)](overlap_joint_kernel_dec24.md)
blob **50907fe5a28c16106122195226200267b9c534e8**.
Use the same equal sides, fixed common target, cutoff
sequence and onsets as in profiles. The sea, equation and
all ordinary fields have **zero** bare mass. We keep the
original spacings $a$, period $d$, side $n=d/a$ and
$\varepsilon=10^{-9}$ of that estimate.

## 1. Insertions at their actual resolutions

Use the entire chain through any depth $J$ with
$3^J\le n/32$. On actual retained tags at width
$h=3^k$, $0\le k\le J$, use the original signed
coisometry $Q_h$ and the column $v_h=(ah)^2Q_h^Tf_h$
of joint kernel §1, with deterministic spin-color
data $f_h$ in the counting norms. Keep the whole
sum $v$ of these columns in each tag. The two
tests are
$$
 \begin{aligned}
  &\sum_{\substack{h\\\mathrm{levels}}}(ah)^4\|f_h\|^2\le1,\qquad
   \sum_{\substack{h\\\mathrm{levels}}}(ah)^5\|f_h\|^2\le1,\\
  &(ah)^{3/2}h^{1/2}f_h^T Q_hD\lambda,\qquad
                         (ah)^{5/2}f_h^T\chi_k .
 \end{aligned}                                                       \tag{1}
$$
The second norm is used only for ordinary tags
with noise. At $ah\le1$ it is automatic.
Also allow independently selected ordinary and
equation tags of profiles (2) without noise, using
$a^{1/2}v^T\lambda$ and $a^{-1/2}v^TD\lambda$.
Weights outside the unit balls enter by linearity.
The physical power on a retained equation is
the prescribed dual dilation. The ordinary
letter contains the fluctuation of $\chi_k$
around $h^{-1/2}Q_h\lambda$.

For the left odd sources $\xi,\eta$ use equation
tags first. In the integrand include
$\exp(-\xi^T F D C^{-1} F^T\xi/2)$, where the
equation rows in $F$ are $a^{-1/2}v_p^T$.
Write $V$ for the matrix with ordinary rows
$v_q^T$. With all fermions integrated at fixed
links, [zero transfer §1](overlap_zero_transfer_series_dec24.md)
blob **8d879b73eb2b8fa639abed008bfd295aec607016** and
[words (2)](overlap_occupied_words_dec24.md) give
the following **undivided** identity:
$$
 \begin{aligned}
  M_{pq}&=v_p^TC^{-1}v_q,\qquad
  u_{q,l}=\sqrt{a3^{l-1}}\!
          \sum_{\substack{l\le k\le J\\\mathrm{levels}}}v_{q,3^k},\\
  N_{pq}&=\sum_{\substack{1\le l\le J\\\mathrm{births}}}
                         u_{p,l}^TC^{-1}u_{q,l},\\
  Z_{\rm c}&=\exp(\xi^TM\eta+\eta^TN\eta/2),\\
  Z&= Z_{\rm c}\exp(a\eta^TVC^{-1}V^T\eta/2)
                           \Phi(\Psi;a^{1/2}V^T\eta).              \tag{2}
 \end{aligned}
$$
In $M$ the slots are equation and ordinary, in
$N$ both ordinary. The extra fine tags have zero
birth columns. Indeed square completion at positive
mass cancels the equation self-pair against the
subtraction and leaves $M$ against the ordinary
letter. This factorization extends to zero by
the polynomial identity in the mass before dividing
by any Pfaffian. The ordinary polynomial has the
contact and centered word factors in (2) on every
rank by words (2). The noise multiplier between
$v_{p,h}$ and $v_{q,h'}$ is
$a(\min(h,h')-1)/2$, since each shared birth
adds $a3^{l-1}$. Passage to field order at
degree $b$ costs $(-1)^{b(b-1)/2}$. Thus no
equation pairs with the independent noise.

For a finite tag list and nonnegative radii of
sum at most $R$ in each kind, write $\|Y\|_r$
for the sum of absolute ordered coefficients
of $Y$ times the products of their radii.
Let $p_0=\langle\Omega_+,\Psi\rangle$ and
$\mathcal Z=\int p_0\,d\mu$, with $d\mu$ the
original gauge weight. Then
$$
 \boxed{\begin{aligned}
  \frac1{\mathcal Z}\int\|p_0 Z_{\rm c}\|_r\,d\mu
       &\le C_R,\\
  \frac1{\mathcal Z}\int\|Z-p_0 Z_{\rm c}\|_r\,d\mu
       &\le C_R a^{2\varepsilon}.
 \end{aligned}}                                                     \tag{3}
$$
For the tail of degrees at least $b_0$ one
may take $2^{-b_0}C_{2R}$ in place of $C_R$.
The absolute values are before gauge averaging.
The reference term includes the actual entire
joint noise. Its coefficients and the error
may be tested against any gauge observations
of modulus at most one, different for each
ordered subset.

## 2. Simultaneous multiplication at fixed gauge orbit

Take independent Haar rotations $g_x$ at every
site with the underlying links fixed. Write
$\|\cdot\|_{L^q(g)}$ for the rotation norm and
$\|\cdot\|$ for the counting norm on columns.
After removing the unitary fine transformation,
each column depends on the rotations only
through the adjoint at each summand's root.
[Roots §3](overlap_joint_roots_dec24.md)
blob **02da315a26f728eb4f15e10f4606a220dd4fd56d**
therefore gives
$$
 \left\|\,\|v_p\|\,\right\|_{L^q(g)}\le C\sqrt q
         \quad(2\le q<\infty),\qquad
 \sum_{\substack{1\le l\le J\\\mathrm{births}}}
                        \|u_{p,l}\|^2\le(\sqrt3-1)^{-2}.           \tag{4}
$$
For the first inequality at a single root the
overlap of widths $h,h'$ is bounded by
$(\min(h,h')/\max(h,h'))^2$ by the smaller
volume alone, also for the additional paths.
Thus the sum of squared bounds of independent
centered root contributions is at most $5/4$.
The second inequality holds pointwise by joint
kernel (3). Neither estimate uses a positive
mass.

Let $T_m$ be the coefficient on $m$ ordinary
tags of the last factor of (2), with $T_0=p_0$.
As a function of $g$ it is a polynomial of total
degree at most $m$ in **adjoint matrix entries**.
Indeed after gauge covariance cancels the
transformations of the ket and each fine slot,
only one root matrix per letter remains. We
need the bound
$$
              \|T_m\|_{L^2(g)}\le C^m\|T_m\|_{L^1(g)} .             \tag{5}
$$
Here is a proof independent of the number of
rotations. Identify a single $\mathrm{SU}(2)$
with the unit quaternions, with normalized
surface measure on $S^3$. Each adjoint matrix
entry is quadratic in the four real coordinates.
A polynomial of degree at most $2m$ on the
product of spheres has a finite expansion in
products of spherical harmonics of total degree
at most $2m$, by homogeneous harmonic decomposition
in each variable.

On one sphere multiply the harmonics of degree
$j$ by $\rho^j$. Choose $0<\rho<1$ so that
$$
        \sum_{\substack{j\ge1\\\mathrm{harmonic\ degrees}}}
                         (j+1)^2\rho^{2j}\le1/16 .
$$
The sum of squared moduli of the elements of
an orthonormal basis in degree $j$ is constant
by rotation invariance, with integral equal to
the dimension $\binom{j+3}3-\binom{j+1}3=(j+1)^2$.
Thus on any centered $f$ the image $u$ has
$\|u\|_\infty\le\|f\|_2/4$ by Cauchy–Schwarz,
and is still centered. For a complex constant
$c$ the fourth power of the image of $c+f$
has integral bounded by
$$
 |c|^4+6|c|^2\|f\|_2^2/16+4|c|\|f\|_2^3/64
             +\|f\|_2^4/256
        \le (|c|^2+\|f\|_2^2)^2 .
$$
The linear term has zero integral. This proves
contraction from $L^2$ to $L^4$. For a product
apply the first contraction inside the other
$L^4$ norm, use Minkowski to pass from
$L^4_y L^2_x$ to $L^2_x L^4_y$, then apply
the other contraction. Iterate over the sites.
The inverse on the finite degree space costs
at most $\rho^{-2m}$ in $L^2$ by orthogonality.
Therefore $\|T_m\|_4\le\rho^{-2m}\|T_m\|_2$.
Interpolation $\|T_m\|_2\le
\|T_m\|_1^{1/3}\|T_m\|_4^{2/3}$ proves (5)
with $C=\rho^{-4}$, including the zero polynomial.

## 3. Sum of the full series

On any ordered list of $l$ tags let $G_l$ be the
coefficient of the product of the two exponentials
in (2). For positive even $l$ it is the Pfaffian of
the skew form on those rows. Put the equation columns
in a first copy, the ordinary columns in a second
copy and use the off-diagonal unitary skew block
with upper part $C^{-1}$ and lower part
$-(C^{-1})^T$. Add a separate copy with skew form
$C^{-1}$ for each noise birth and one for the
ordinary fine contact with column $\sqrt a\,v_q$.
Every row in the resulting direct sum has norm
at most $C(1+\|v_p\|)$ by (4). The determinant
of the induced matrix is bounded by the square
of the product of the row norms, by exterior
powers of the contraction and the Gram inequality.
Taking the square root bounds $|G_l|$.
For the difference from the coefficient of
$Z_{\rm c}$, multiply the contact skew form
by a scalar in $[0,1]$ and integrate its
derivative. Choosing one differentiated pair
costs at most $l^2$ choices and
$a\|v_p\|\|v_q\|$ on that pair. Use the same
Pfaffian bound on the other rows. By Hölder
at $2l$ in (4), this gives
$$
 \begin{aligned}
 \|G_l\|_{L^2(g)} &\le (C\sqrt{1+l})^l,\\
 \|G_l-[Z_{\rm c}]_l\|_{L^2(g)}
                   &\le a (C\sqrt{1+l})^l .
 \end{aligned}                                                       \tag{6}
$$
Here brackets select that ordered list.
The odd coefficients are zero and the second
line vanishes at $l=0$. The same proof bounds
$[Z_{\rm c}]_l$ in $L^q(g)$ by
$(C\sqrt{q(1+l)})^l$ for every fixed $q\ge2$.

In a coefficient on $b=m+l$ tags split off
any $m$ ordinary tags for $T_m$. Gauge invariance
permits inserting the rotation average into the
integral of $|G_l T_m|$. Apply Cauchy–Schwarz in
that average only, then (5), (6), and integrate
the resulting rotation mean of $|T_m|$ using
invariance again. By profiles (3), for $m>0$,
$$
 \frac{\int |G_l T_m|\,d\mu}{\mathcal Z}
       \le (C\sqrt{1+l})^l
              [C a^\varepsilon (1+m)^{9/10}]^m .                 \tag{7}
$$
Only $m\ge2$ contributes here. For $m=0$ the
same argument uses the invariant $p_0\ge0$,
with integral $\mathcal Z$. In the difference
use the extra factor $a$ in (6) in this case.
Consequently on each list the error costs
at most $a^{2\varepsilon}[C(1+b)^{9/10}]^b$,
including all at most $2^b$ splittings and
their exterior signs. The error at $b=0$
is zero. The bound on the reference coefficient
omits $a^{2\varepsilon}$. The sum
$$
 \sum_{\substack{b\ge0\\\mathrm{total\ degrees}}}
             \frac{(2R)^b}{b!}[C(1+b)^{9/10}]^b<\infty
$$
proves (3), since the sum of the radius products
over all $b$-subsets is at most $(2R)^b/b!$.
Doubling the radii proves the tail. The estimates
pass to countable tags with summable radii by
finite exhaustion.

In (7) the centered factor is always evaluated
in the same field as the other factors. There is
no product of independent gauge averages and no
inverse sea density on a null sector. In particular
(3) includes all singular saturations and all
near-zero contributions **in the original physical
coefficients**. Absolute summation after independently
tagging each singular value, insertions of unbounded
gauge composites and a continuum limit of the mixed
and noise connections are separate questions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
