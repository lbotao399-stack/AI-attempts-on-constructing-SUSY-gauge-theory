# Signed terminal precision on the recovered October calendar

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149). At a fixed physical period use a nonempty prefix of the recovered October gauge history, integrate its terminal links, and use the published normalized Majorana kernel. The terminal fermion is evaluated at zero after taking the quadratic coefficient. The fine side is $N$, the fine stiffness is $\beta$, the product of the block factors is $L$, and the last factor is $\ell$. We use the [unmodified clamped flat-forest theorem][forest] with $m\ge-b_0/\beta$, $0\le b_0<u<2/x$, in the physical cap. Its positive auxiliary real-part margin is $h'=((1-\theta)u-b_0)/\beta$ for a sufficiently small fixed $\theta>0$. The interval includes $m=-3g_N^2/25$ for $g_N^2=4/\beta$ at sufficiently large cutoff.

In the [composed kernel][kernel], $Q_L$ is the ordered contraction of the sampled averages, $c_L$ the terminal Gaussian contact, and $D_W(m)$ the original Wilson matrix. Hold the actual tagged gauge history fixed. Where the inverses exist, the charge-stripped terminal covariance and clamped fine precision are
$$
 G_L=c_L+L^{-1}Q_LD_W(m)^{-1}Q_L^\dagger,\qquad
 A=D_W(m)+L^{-1}Q_L^\dagger c_L^{-1}Q_L,\qquad
 \ell^{-1}I\le c_L\le\frac{3}{2\ell}I .
$$
The Hessian of the terminal effective quadratic action after integrating this history means the charge-stripped negative quadratic coefficient of the unnormalized retained fermion polynomial, divided by its signed value at zero, with the source's factor $1/2$. Denote the resulting precision by $\langle G_L^{-1}\rangle$. Equivalently this is the signed average of the fieldwise action coefficient wherever that description is nonsingular. The coefficient is well defined by cofactors at all fields. The linear coefficient is zero by fermion parity, so taking the logarithm at zero yields the same normalized quadratic coefficient.

For constants $C,c>0$ depending on the physical period and the strict forest margin, the Hermitian part obeys
$$
 \operatorname{Re}\langle G_L^{-1}\rangle
 \ \ge\ \left[
 \left(\frac{3}{2\ell}+\frac1{Lh'}\right)^{-1}
 -C\ell\left(1+\frac{\ell}{Lh'}\right)e^{-c\beta^2}\right]I .           \tag{1}
$$
On any fixed terminal side $N_{\rm out}$ of the selected calendar, $L=N/N_{\rm out}$ and the last factor is fixed. In the operator norm,
$$
 \|\langle G_L^{-1}\rangle-\langle c_L^{-1}\rangle\|
 \le \frac{C\ell^2}{Lh'},\qquad
 \liminf_{N\to\infty}\lambda_{\min}(\operatorname{Re}\langle G_L^{-1}\rangle)
 \ge \frac{2\ell}{3}.
                                                               \tag{2}
$$
The expectation of $c_L^{-1}$ uses the same signed clamped partition. At a moving terminal level (1) retains its displayed dependence on $L,\ell$ and $h'$. The ratio-three intermediate lift $L_2=D_1+Q_2^\dagger Q_2$ has its own [mean-gap calculation][lift].

## The good-field and exceptional-field integrals

On the event of no bad Neumann boxes the [forest form][restore] gives $\operatorname{Re}D_W(m)\ge h'I$, and the clamped vacuum orientation is positive. For a terminal vector $v$, set $w=D_W(m)^{-1}Q_L^\dagger v$. With the given counting-space Hermitian inner product,
$$
 \operatorname{Re}(v,G_Lv)\ge (v,c_Lv)+L^{-1}h'\|w\|^2,
 \qquad
 \|G_Lv\|^2\le
 \left(\|c_L\|+(Lh')^{-1}\right)
 \left((v,c_Lv)+L^{-1}h'\|w\|^2\right).
$$
For the second inequality test against an arbitrary unit vector, apply Cauchy–Schwarz first to the two contact square roots and to $Q_L w$, then to the two scalar terms. Substituting $v=G_L^{-1}y$ gives the first term of (1).

For every retained quadratic coefficient the original polynomial identity is the clamped vacuum times
$$
 G_L^{-1}=c_L^{-1}-L^{-1}c_L^{-1}Q_L A^{-1}Q_L^\dagger c_L^{-1}.       \tag{3}
$$
Expanding the two linear terminal couplings in the [composed kernel, equation (6)][kernel] gives the first complementary Majorana tensor in the second term. The original site charge converts it to the displayed inverse. The contact determinant $\det(c_L)^{1/2}$ multiplies both terms. Thus the identity after multiplying by the oriented Pfaffian is polynomial in the fine precision, including at its zeros. Complex test rows can be split into their real and imaginary parts at a constant price. For unit terminal tests the two fine row norms are at most $\ell$. Their test directions may depend measurably on the gauge history since the [forest estimate][restore] bounds the full source comass.

On the union of bad rectangles the absolute vacuum and the absolute first cofactor on any two unit fine tests, each divided by the original signed partition, are at most $Ce^{-c\beta^2}$ and $C(h')^{-1}e^{-c\beta^2}$, respectively. Indeed in the positive auxiliary expansion the empty bonus-removal term restricted to the union is bounded by the auxiliary union probability times the Wick row costs. All nonempty terms have total weight at most $(e^T-1)$ times the row costs, with $T\le Ce^{-c\beta^2}$; the signed denominator costs at most $(2-e^T)^{-1}$. The good vacuum therefore has relative weight $1+O(e^{-c\beta^2})$. Applying these three comparisons to (3) and to the good-field lower bound proves (1). Without restricting to the bad union the two-row bound is $C/h'$ in the same signed-vacuum units. Applying it to (3) gives the norm bound in (2), including for arbitrary unit test vectors. The calendar has $\beta=O(\log N)$ at fixed physical period. Taking the lower limit in (1) proves the last assertion of (2).

The [independent AI calculation](reviews/funded_terminal_precision.md) also checks the singular first-cofactor identity.

[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md
[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md
[restore]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forest_mass_window.md
[lift]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/gauge_orbit_mean.md
