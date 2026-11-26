# The first clamped Wilson step at any odd factor

Let $\ell\ge3$ be the first blocking factor, $N$ the fine side in sites, $V_c=(N/\ell)^4$ the coarse volume and $\beta$ the coefficient of the normalized fundamental Wilson plaquette defect. Integrate the outgoing October gauge field and set the retained fermion to zero. The [odd-factor kernel][odd] contributes the constant $\ell^{-6V_c}$ and replaces $D_W(m)$ by $D_W(m)+Q^\dagger Q$, with $Q$ the centered adjoint path average in the original fine field. At fixed physical period the [funded calendar](../../october/selected_lattice_curvature.md) satisfies $\beta/\log N\to11/(3\pi^2)$.

**Private-link degree.** Fix all fine links except one unit quaternion. Each path in one entry of $Q$ is shortest inside its centered cell. It meets the chosen unoriented link at most once, including lifts across the thermal seam. An adjoint rotation and its inverse are quadratic in the four quaternion coordinates. Only the twelve spin–color rows at the center of the single cell containing that internal bond can therefore vary, each with degree at most two. An intercell bond changes no row. This uses the centered cell partition and holds for every compatible period.

In the clamped Gaussian the factor at center $X$ is
$$
 \exp[-(Q\lambda)(X)^T C_c(X)(Q\lambda)(X)/2],
$$
where $\lambda$ is the original fine Grassmann field and $C_c(X)$ its coarse charge form. This is an exterior polynomial in the twelve odd linear forms $(Q\lambda)(X)$ of degree at most twelve. Its quaternion degree is at most $24$, for any entries of the physical charge form. In the original bare exponential every varying hopping quadratic uses one spin–color coordinate from each endpoint. There are at most twelve such factors in any nonzero monomial and their quaternion degree is at most $24$. Multiplication and Berezin integration against any fixed fine coordinate-source monomial give degree at most $48$. Thus the *whole* complementary-Pfaffian tensor is a polynomial of uniformly bounded degree in each private link. Its comass is taken after assembling its coefficients. The constant determinant stays in every integral. The final gauge transition integrates to one conditional on the same fine field.

Apply the [one-link tube estimate and disjoint two-plaquette argument](../ward_ensemble/bare_wilson_plaquette_gap.md) with polynomial degree $48$. The Wilson tilt of each private link still has concentration parameter at most $6\beta$. The estimate applies to a tensor-valued polynomial in the comass norm. If it vanishes identically on a conditional fiber, that fiber contributes zero. For a fixed sufficiently small $\eta>0$ the failure probability per test is at most $1/64$ at threshold $\eta/\sqrt{1+\beta}$, in each nonzero source-order law. The rectangle argument with $B=\lfloor\sqrt{1+\beta}\rfloor$ gives the same event at all orders,
$$
 G=\{\operatorname{Re}D_W(0)\ge 2gI\},\quad
 g=\frac{1}{2(2592\eta^{-2}+650)(1+\beta)},\qquad
 \delta=N^4 4^{-B^4/81}.
$$
Its complement has relative weight at most $\delta$ under each absolute clamped comass, uniformly in the real mass. On $G$, for $m\ge-g$, the clamped operator and its continuation to all larger real masses have Hermitian part at least $gI$. The charge-normalized Pfaffian thus retains its positive heavy-mass orientation. Wick's Pfaffian on any orthonormal $2q$-frame has modulus at most $g^{-q}$ times the positive body there. Writing $I_q$ for the full absolute $2q$-source comass integral and $Z$ for the signed clamped partition,
$$
 \mathbb P_{|\mathrm{Pf}|}(\mathrm{Pf}<0)\le\delta,\qquad
 Z\ge(1-2\delta)I_0,\qquad
 (1-\delta)I_q\le g^{-q}I_0 .
$$
Here $I_0>0$ for sufficiently large $N$, since the bare Wilson law assigns positive measure to $G$ by the same rectangle bound at polynomial degree zero. At fixed physical period $\delta\le e^{-c\beta^2}$ eventually. No lower growth rate on $\ell$ is needed. The calculation concerns the first clamped step and original fine sources.

[odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md

[Independent AI scope review](october_terminal_deletion_review.md)
