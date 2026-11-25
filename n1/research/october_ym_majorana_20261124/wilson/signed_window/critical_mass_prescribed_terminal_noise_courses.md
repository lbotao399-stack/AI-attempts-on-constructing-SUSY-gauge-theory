# Comparing two Wilson blocking courses at every prescribed terminal field

Fix every terminal gauge link in the [last-three-scale Wilson comparison](critical_mass_terminal_noise_courses.md), including the distinguished link of value $w\in SU(2)$. Keep $M\ge2$ fixed, $N=3^jM$, $j\ge2$, the two terminal stiffness ratios $t/\beta\to s$, $t'/\beta\to s'$ strictly positive and unequal, and penultimate stiffnesses at most $C\beta$. Use the original gluino zero pin or keep its full terminal fermion source polynomial. There is a gauge-invariant test of the last three fields, measurable with the prescribed tuple, of supremum at most $C_{s,s',C}(1+\beta)^7$ and conditional means exactly one and zero for the two courses. Every original unnormalized pinned source coefficient whose extra multipliers omit two specified intercell penultimate links therefore obeys
$$
                 Z_s(QF;w)=Z_s(Q;w),\qquad
                 Z_{s'}(QF;w)=0 .
$$
The notation $w$ singles out the chosen coarse edge; all other terminal gauge values are also fixed. The estimate is uniform in this tuple, the mass, all earlier steps and all other links. Division uses the corresponding true scalar wherever it is nonzero. On physical logarithmic running the test cost is a power of $\log N$.

**Conditional ratio.** In the final coordinate of the ordered forest, take two of the $27$ private intercell penultimate links in different transverse strings of the same terminal edge. At fixed exterior and antepenultimate field, their left and right string factors are fixed. Translate the two variables by these factors to unit quaternions $u,v$, preserving Haar probability. The mean for the distinguished kernel is
$$
                  A=B+d(u+v),\qquad d=1/27,\qquad |B|\le25/27 .
$$
All other final gauge kernels and every actual terminal gluino coefficient are independent of these two links, by the [private string and pin argument](critical_mass_terminal_noise_courses.md). Before conditioning on the prescribed distinguished output, the two variables are independent penultimate noises. Their log densities are constants plus linear forms in $u,v$, each of norm at most $C\beta$. At $w$ the final log kernel is $t\,w\cdot A-\log Z(t|A|)$, with $Z$ the original one-link Haar normalization. Write $p,p'$ for the two positive *normalized* conditional densities of $(u,v)$ given the full exterior, including $w$. Their log ratio $\ell=\log(p/p')$ is a sum of one function of $u$, one function of $v$, and
$$
                -h(|A|),\qquad h(a)=\log Z(ta)-\log Z(t'a).
$$
Any differing penultimate means, stiffnesses and conditional normalizing constants occur in the separate one-variable terms. Both $\log p$ and $\ell$ are $C_1\beta$-Lipschitz on $SU(2)^2$ with the product geodesic distance, since $|(\log Z)'|\le1$ and $|A|$ is Lipschitz.

Interchange the course labels in the following bound if necessary so $s>s'$. For $L(k)=(\log Z)'(k)$ one has $L(0)=0$ and $L'(k)>0$, the variance of the Haar trace coordinate in its tilted law. Continuity and strict positivity on $[0,1]$, followed by monotonicity beyond one, give $L(k)\ge c\min(k,1)$ for $k\ge0$. Consequently at every $0<a\le1$ for sufficiently large $\beta$,
$$
 \frac{h'(a)}{a}=\frac{tL(ta)-t'L(t'a)}a
 \ \ge (t-t')\,c\min(t',1/a)\ge c_1\beta .
$$

**A mixed difference on two Haar links.** At every pair $(u,v)$ choose a unit quaternion-space vector $e$ perpendicular to $B,u,v$ in $\mathbb R^4$. It is a tangent direction at both $u$ and $v$. For $\delta=1/\beta$ perturb them independently to $u_\pm=u\cos\delta\pm e\sin\delta$ and $v_\pm=v\cos\delta\pm e\sin\delta$. Set $a_0=|B+d(u+v)\cos\delta|$. At the two opposite-sign corners the radius is $a_0$; at the two equal-sign corners it is $(a_0^2+4d^2\sin^2\delta)^{1/2}$. The mixed difference of $\ell$ on these four corners cancels all its one-variable terms. Its magnitude satisfies
$$
 2\left[h\!\left((a_0^2+4d^2\sin^2\delta)^{1/2}\right)-h(a_0)\right]
 \ge4c_1\beta d^2\sin^2\delta\ge c_2/\beta .
$$
Each corner is a genuine gauge field and its radius is at most one. At least one corner therefore has $|\ell|\ge c_2/(4\beta)$. By the Lipschitz bound a product-geodesic ball of radius $c_3/\beta^2$ about that corner belongs to $D=\{|\ell|\ge c_2/(8\beta)\}$. For each base $x=(u,v)$ this ball lies within a ball of radius $C_2/\beta$ about $x$, on which $p$ is bounded below by a constant times $p(x)$. Normalized product Haar measure $H$ gives each sufficiently small ball of radius $r$ mass between $c r^6$ and $C r^6$, by the two three-sphere radial volume formulas. Therefore
$$
 \int_{D\cap B(x,C_2/\beta)}p(y)\,dH(y)\ge c_4\beta^{-12}p(x).
$$
Integrate over $dH(x)$, use Fubini and the volume upper bound for the large ball. This gives $\int_Dp\,dH\ge c_5\beta^{-6}$. The total variation distance satisfies
$$
 \frac12\int |p-p'|\,dH
       =\frac12\int |1-e^{-\ell}|p\,dH
       \ge c_6\beta^{-7}.
$$

Let $H_+=\{p\ge p'\}$ and let $\mathbb P,\mathbb P'$ be the two normalized conditional laws just computed. The measurable test
$$
 F=\frac{\mathbf1_{H_+}-\mathbb P'(H_+)}
          {\mathbb P(H_+)-\mathbb P'(H_+)}
$$
has the claimed uniform bound, since its denominator equals the conditional total variation distance. Its two conditional expectations are identically one and zero. All defining ratios use the actual positive gauge kernels, and transform equivariantly under changes of endpoint frames, making $F$ invariant. Restore each conditional positive gauge normalizer before integrating the exterior. It multiplies the corresponding equality on both sides. The original signed pin or source coefficient factors out of this conditional integral. Thus the two identities hold for every prescribed terminal tuple before any division by a signed number. This test requires the preceding fields and both specified schedules. A lower bound on the physical signed pin itself at a Ward mass remains open.
