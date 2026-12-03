# All fixed connected additive scalar orders on the signed high-stiffness family

Use the original signed Wilson–Majorana law, its spatially periodic and temporally AP spin structure, and the [good-event estimates at $\beta(a)=a^{-40}$](reference_signed_stiffness.md). Fix $m_a/a\to M\in\mathbb R\setminus\{0\}$, hence $|m_a|\ge\mu a$ eventually for some $\mu>0$, with $|m_a|\le1/2592$. In particular either $m_a=\mu a$ or $m_a=-\mu a$ is allowed. The same parameters and the same reference prescription are used for every period and every fixed order.

Write $\Gamma_{a,N}^{(r)}(u_1,\dots,u_r)$ for the derivative in $r$ distinct *labels* of the original $\log Z$ at zero independently added site masses. Sites may coincide. For a smooth compact joint test supported in $K^r$ define

$$
 \mathcal H_{a,N}^{(r)}(F)=a^r\sum_{u_1,\ldots,u_r}
              F(au_1,\ldots,au_r)\Gamma_{a,N}^{(r)}(u_1,\ldots,u_r).
$$

Let $\mathcal H_{a,\infty}^{(r),0}$ denote the same finite-support sum with the connected cycle kernels of the free infinite Wilson lattice at the **same** $m_a$. At fixed rectangular physical periods $P_\nu=aN_\nu$ with $P_{\min}>2\operatorname{diam}_\infty K$, choose a chart embedding with all seams outside the source. Every support pair then has $|u_i-v_i|\le N_i/2$. In this geometry,

$$
 \limsup_{a\downarrow0}\left|\mathcal H_{a,N}^{(r)}(F)
                -\mathcal H_{a,\infty}^{(r),0}(F)\right|
 \le C_{K,r}\|F\|_\infty \sum_{s=1}^r b(P)^s,\qquad
 b(P)=C\mu^{-3}P_{\min}^{-6}.                                                \tag{1}
$$

The finite-spacing good-event estimate has period-dependent constants. The inner limsup is taken at **fixed** periods, and the resulting bound is uniform as $P_{\min}\to\infty$. Equation (1) controls the entire connected scalar coefficient with the original coincident-site derivatives. Finite-order local subtractions below turn it into a distributional bound for each fixed degree. The scalar family is a single source channel of D10.

### A common mixed-entry approximation on the good configurations

On $G$ all fundamental plaquette chords are at most $a^{16}$. The signed high-stiffness theorem gives positive vacuum weight on $G$, a periodic gauge with commuting flat comparison holonomies, and $\|D-D_{\rm fl}\|=O_P(a^7)$, with both inverse norms bounded by $2/|m_a|$. Thus $\|D^{-1}-D_{\rm fl}^{-1}\|=O_{P,\mu}(a^5)$. Place the four seam hyperplanes outside the fixed chart. In this frame the flat mixed propagator is the sum of the three adjoint colour projectors times the corresponding **shifted** free spinor Fourier sums. This uses the full flat holonomy, including the prescribed AP sign on time. An additional constant colour diagonalization cancels in the free colour-identity kernel.

Let $S_m(h)$ be the infinite free spinor-colour coefficient. The symbol obeys $\|\partial^\alpha D_m(p)^{-1}\|\le C_\alpha(|m|+|p|)^{-1-|\alpha|}$ near zero and is smooth with uniform derivatives away from zero. Indeed its squared singular-value formula in the signed stiffness proof bounds its smallest singular value below by $c(|m|+|p|)$ near zero for both signs of $m$ in the cap. Differentiation of the inverse gives the estimates. The dyadic annulus argument in [the local Wilson estimate, (5)](reference_locality.md) therefore gives $\|S_m(h)\|\le C(1+|h|_\infty)^{-3}$. Moreover the order-six derivative has $L^1$ norm at most $C|m|^{-3}$. Integration by parts in the largest coordinate yields $|S_m(l)|\le C|m|^{-3}|l|_\infty^{-6}$ for $l\ne0$, with matrix norms understood. The shifted discrete Fourier coefficient in the chart equals the sum of images $S_m(h+Nn)$ with phases of modulus one, where $(Nn)_i=N_i n_i$. This is absolutely convergent for $m\ne0$. At $|h_i|\le N_i/2$, all $n\ne0$ images together cost at most $C|m|^{-3}N_{\min}^{-6}\sum_{n\ne0}|n|_\infty^{-6}$. Thus, in the same frame for **all** sites in the chart,

$$
 G_U(u,v)=S_{m_a}(u-v)+E_U(u,v),\quad
 \sup_{u,v,U\in G}\|E_U(u,v)\|\le a^3 b(P)+O_{P,\mu}(a^5).                 \tag{2}
$$

Scalar marks commute with the site gauge changes, so the traces of ordered cycles computed in this frame are exactly the original ones.

### Exceptional configurations and the signed logarithm

Use commuting source tags $t_i$ for $P_{u_i}$, the physical site projectors on all twelve original modes. Work with their squarefree coefficients (equivalently $t_i^2=0$ after taking the coefficients); repeated sites retain independent labels. For a subset of size $j\le r$ the undivided coefficient of the oriented Pfaffian on **any** field is bounded by $r^j10^{6V}$ by applying multivariate Cauchy at $|t_i|=1/r$, since $\|D+\sum_i t_iP_{u_i}\|\le10$. On $G^c$ the physical numerator and the unmarked vacuum, divided by $Z$, are therefore smaller than every power of $a$ at fixed $P$, uniformly in the sites, by the [exceptional-event estimate (5)](reference_signed_stiffness.md). On $G$ the normalized marked moments at degree $j$ are $O_r(|m_a|^{-j})$, using the finite-rank site projectors in the trace-log expansion or the finite Wick expansion. Also $Z_G/Z=1+O_{P,L}(a^L)$ for every $L$, $Z_G=\int_G w\,dg_W>0$. Consequently the normalized full moments differ from those of the good positive probability by errors smaller than any fixed power of $a$. The same holds for their connected coefficients: the latter are fixed finite polynomials of these moments at each $r$, and multiplication by fixed powers of $1/a$ preserves this error property. The sum in (1) costs at most $O_{K,r}(a^{-3r})$, which this estimate absorbs. No Pfaffian inverse or sign choice has been made on the bad set.

### Cutting one or more edges in every cycle

On $G$ let $L_U(t)$ be the conditional log Pfaffian ratio and $L_0(t)$ its deterministic infinite-flat counterpart. The latter needs only the finite-rank connected kernels on the labelled sites; it requires no infinite-volume partition. The coefficient on a nonempty set of $j$ labels is given by $\frac12(-1)^{j-1}/j$ times the sum over all $j!$ ordered cycles of the spin-colour trace of the consecutive propagators, from $\frac12\operatorname{Tr}\log(1+G\sum_i t_iP_{u_i})$. This includes length-one loops and repeated coordinates. From (2), each term of $[t^I](L_U-L_0)$ is a sum of cycles with **at least one error edge**. The other edges carry $S_{m_a}$.

Since $L_0$ is deterministic, the relevant log difference is exactly

$$
 \log\mathbb E_G\exp(L_U(t)-L_0(t)).
$$

Both formal series terminate on squarefree tags. Expanding the exponential and then the logarithm, the coefficient with all $r$ labels is a finite linear combination of products of expectations of products of cycle differences on disjoint nonempty label blocks. Every label occurs exactly once. In an individual expanded term let $s$ be the total number of error edges, so $1\le s\le r$. Bound each error by $\epsilon=a^3 b(P)+O_{P,\mu}(a^5)$ before taking expectations, and each remaining edge by $C(1+|u-v|_\infty)^{-3}$. Deleting the $s$ marked edges from the disjoint circles leaves exactly $s$ paths on the labelled vertices, including isolated vertices for length-one loops or adjacent cuts. Coincident physical sites do not identify these summation labels.

Sum each path starting at one endpoint. The root site has at most $C_K a^{-4}$ choices. Each of the remaining $r-s$ edges has conditional sum at most $C_K/a$, since four-dimensional shells cancel three of the powers in $(1+|h|_\infty)^{-3}$. The actual site sum includes coincidences already. With the physical prefactor $a^r$, the term is bounded by

$$
 C_{K,r}\|F\|_\infty\,a^r\,\epsilon^s(a^{-4})^s(a^{-1})^{r-s}
       =C_{K,r}\|F\|_\infty(\epsilon/a^3)^s .
$$

This proves (1). Only the number of diagrams and compact-chart constants depend on $r$. All gauge histories in each physical moment share its one original denominator.

### A fixed local prescription for all connected scalar coefficients

First replace every joint test by its permutation average $F_{\mathrm{sym}}=(r!)^{-1}\sum_\pi F\circ\pi$ and use this average for all following occurrences of $F$, including the anchored jet. Both bare connected readings are symmetric in the labels, and taking the average preserves the stated bounds. The counterterms therefore have the same permutation symmetry as derivatives of a single scalar logarithmic generating functional. For $r=1$ subtract the free one-point coefficient on the same test and set its reference renormalized value to zero. For $2\le r\le4$ let $d=4-r$. In relative coordinates $w_i=X_i-X_1$, $2\le i\le r$, define $JF$ as the total-degree-$d$ Taylor polynomial at $w=0$ of $F(X_1,X_1+w_2,\ldots,X_1+w_r)$ multiplied by a fixed smooth compact displacement cutoff equal to one near zero. Fix this cutoff in physical units for each arity, independently of $a,P$. For $r\ge5$ set $JF=0$. Subtract $\mathcal H_{a,\infty}^{(r),0}(JF)$ from the **full** coefficient. Its dependence on $F$ uses only its jets at the complete diagonal. The comparison with the free reading on $F-JF$ is still (1).

Here is the free power count, including partial collisions. In a given ordered cycle take dyadic shells for the largest edge length in lattice units (use a first shell including zero and one). At shell radius $R\ge1$ remove one largest edge, whose cost is at most $C R^{-3}$. The remaining $r-1$ edges form a path. On summing each edge up to length $2R$ its cost is at most $C R$; the root has at most $C_K a^{-4}$ sites, also for the compactly cut-off Taylor subtraction. Including $a^r$, the shell cost before testing is $C_{K,r}(aR)^{r-4}$. When the largest physical separation is small the Taylor remainder contributes $C_r\|F\|_{C^{d+1}}(aR)^{d+1}$ for $r\le4$, since each displacement from $X_1$ is a sum of at most $r-1$ edges. Thus the sum over shells with $aR\le\eta$ is $O(\eta+a)$ for $r\le4$ and $O((\eta+a)^{r-4})$ for $r\ge5$. The contribution from a small edge of length $\le\varepsilon/a$ while the largest physical edge is at least $\eta>0$ also tends to zero uniformly as $\varepsilon\downarrow0$ after $a\to0$: remove the large edge, costing $C_\eta a^3$, and give the specified small path edge the sum $C(1+\varepsilon/a)$ in place of $C_K/a$. A finite union over edges suffices. This proves local integrability at every proper collision without any additional proper-diagonal counterterm for a single connected flat cycle. The first-shell and path estimates include all repeated lattice sites.

For $m_a/a\to M\ne0$, $a^{-3}S_{m_a}(h_a)$ tends to the continuum free massive propagator at every $ah_a\to H\ne0$, locally uniformly away from zero. The compact momentum argument and dyadic $R^{-2}$ high-momentum tail in [the scalar pair proof](reference_positive_pair.md) apply with either sign, using the free singular-value lower bound above. Hence on compact configurations whose consecutive points stay separated the flat sum converges by quadrature. Removing the collision cutoffs using the shell estimates proves convergence on *every* smooth compact joint test to the corresponding continuum free connected cycles on $F-JF$. In particular the seminorm costs are order $5-r$ for $2\le r\le4$ and order zero for $r\ge5$, and the degree-one original-minus-reference price in (1) is order zero. The subtractions specify one scalar scheme, without identifying it with a supersymmetric Ward prescription.

The iterated limit of the limsup error from those continuum values vanishes as $P_{\min}\to\infty$ by (1). The proof need not assume an inner limit on each fixed torus, nor establish one there. This is an all-fixed-degree connected **additive scalar mass-source** result for a high-stiffness family whose bare mass has nonzero physical size. General gauge/gluino sources, Ward mass calibration, an interacting hierarchy and frozen D10 acceptance remain open.
