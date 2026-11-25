# Joint spatial plaquette axes and the negative Wilson parity window

The [original negative-mass gap and comass comparison](sharp_spatial_negative_window.md) holds, with the same hypotheses on $N$, $\beta=4\log N/K$ and the temporal trace, throughout $-b/\beta\le m\le0$ for every fixed
$$
         0\le b<\frac{\sqrt2}{108\cdot1350e}.
$$
Here the conclusions are a fine-unit even-to-odd ground gap at least $c_b/\beta$, an odd thermal fraction at time extent $n$ at most $C_bN^3\beta e^{-c_b n/\beta}$, and signed-normalized $2k$-gluino comasses on the cubic torus bounded by $(C_b\beta)^k/[(1-\varepsilon_N)(1-2\varepsilon_N)]$ with $\varepsilon_N\le N^4 e^{-c_{b,K}(\log N)^{3/2}}$. The bound excludes an odd excitation of finite physical energy on this interval. The sign and zeros of a finite-cutoff fitted Ward mass require a separate estimate.

**Joint two-cap test.** In the [three spatial plaquette test](spatial_slice_neumann_gap.md), let $R_i$ denote the adjoint rotations at a common interior vertex, with chord amplitudes $a_i=\|R_i-I\|$ and real unit axes $n_i$ for $i=1,2,3$. A least singular value of the stacked $R_i-I$ at most $h$ yields a real unit $v$ such that the three $\delta_i=|(R_i-I)v|$ satisfy $\sum_i\delta_i^2\le h^2$. For unit directions $u,w$ the operator norm of $uu^T-ww^T$ is the sine of the angle between them. Since $|(R_i-I)v|=a_i\|vv^T-n_in_i^T\|$, its triangle inequality shows, upon choosing $a_1$ maximal, that
$$
    |(R_j-I)n_1|\le\delta_j+\delta_1\quad(j=2,3),\qquad
    |(R_2-I)n_1|^2+|(R_3-I)n_1|^2\le3h^2 .
$$
For the second inequality the matrix taking $(\delta_1,\delta_2,\delta_3)$ to $(\delta_1+\delta_2,\delta_1+\delta_3)$ has squared operator norm three. Identity rotations cause no restriction on the choice of their axes.

For each choice of the maximal face, condition on its private bond and all common exterior data, then drop maximality. Each remaining face still has its own private bond. Its action on $n_1$ has density at most the [five-mode cap constant](five_mode_link_window.md) $D_*(\beta)$ against uniform sphere measure, also conditionally on the other such bond. A uniform sphere point has squared chord from $n_1$ uniform on $[0,4]$. Successive conditioning therefore bounds the joint distribution of the two squared chords by $D_*(\beta)^2/16$ times two-dimensional Lebesgue measure on $[0,4]^2$. More explicitly, integrate a nonnegative joint test over the first bond with the second fixed, then apply the other marginal cap bound to the resulting scalar test of the second bond. The triangle of coordinate sum at most $3h^2$ has area at most $9h^4/2$. Union over the three maximal-face choices now bounds the conditional probability of a successful vertex by
$$
                    \frac{27}{32}D_*(\beta)^2h^4 .                    \tag{1}
$$
This result applies also to the positive forced-box Pfaffian and each absolute comass used in the cited negative-mass proof.

**Low box.** Choose a fixed $u<\sqrt2/108$, put $d=u/D_*(\beta)$ and $h^2=48d$. Then the bound (1) is a constant $p_u=(27/32)(48u)^2<1/3$. Choose $L=\lfloor\epsilon/\sqrt d\rfloor$ for a fixed small $\epsilon>0$. A Neumann eigenvector below $d$ in a box of volume $v$ and sides between $L$ and $2L$ has length function $f$ normalized in $\ell^2$, with $\sum(f-\bar f)^2\le2L^2d\le2\epsilon^2$. Hence $\sqrt v\,\bar f\ge1-2\epsilon^2$, and the fraction of sites with $\sqrt v f<1-\sqrt\epsilon$ is at most $2\epsilon^2/(\sqrt\epsilon-2\epsilon^2)^2$. The original plaquette telescoping gives $\sum s_x^2 f(x)^2\le32d$ over all interior sites, where $s_x$ denotes the stacked least singular value. Thus the fraction of sites both above this length threshold and with $s_x>h$ in the interior is at most $2/[3(1-\sqrt\epsilon)^2]$. The interior site fraction tends to one as $L\to\infty$. By taking $\epsilon$ sufficiently small one obtains a lower bound $p_u+\delta$ on the fraction of successful sites in every low box for some $\delta>0$ uniform at all sufficiently large cutoffs.

In at least one of the eight coordinate parity classes, the successful fraction relative to its full class is at least $p_u+\delta$. Forward test cubes within the class are disjoint. For its count $X$ and cardinality $q\ge v/9$ at large $L$, iterated use of (1) gives $\mathbb E e^{tX}\le[1+p_u(e^t-1)]^q$ for $t>0$, including after conditioning outside the box. The derivative at $t=0$ of the exponent $\log[1+p_u(e^t-1)]-t(p_u+\delta)$ is $-\delta$. A fixed small $t>0$ and a union over all eight classes bound the bad-box probability by $e^{-c_u v}$ for all large $L$.

Finally choose $u<\sqrt2/108$ and $0<\eta<1$ so $b<\eta u/(1350e)$. Since $D_*(\beta)/\beta\to1350e$, all stated masses satisfy $m\ge-\eta d$ eventually. In the auxiliary model the forced-box cost $e^{C_\eta d v}$ is absorbed by the new $e^{-c_u v}$ bound. The signed physical trace and comass comparisons of the cited theorem now apply with $L^3$ a fixed positive multiple of $\beta^{3/2}$ up to rounding. All denominators remain those of the original Wilson theory.
