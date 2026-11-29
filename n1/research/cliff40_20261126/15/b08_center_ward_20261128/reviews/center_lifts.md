# Integrating all fundamental center lifts of the rotating-flux tube

Independent reviewer OpenAI Codex, scope_review, 29 November 2026. Wilson–Majorana B08.3, issue 149. Use the [rotating point-probe construction](../physical_period/rotating_flux.md) with $3\mid N$, $N\ge36$, $t=N/3$, $\beta=4\log N$, $|m|\le1/2592$, $\varepsilon=2^{-24}N^{-3}$ and $r=2^{-400}N^{-40}$. Project its open fine-link tube to the adjoint link space $SO(3)^{4N^4}$ and condition only on this projection. All fundamental link lifts on each fiber carry their original Wilson weights. Any additional integrable, mass-independent, nonnegative weight on the two projected histories with positive normalization is allowed.

**Conditional plaquette law.** Fix a tube lift $U$. Its fundamental plaquette half traces $u_p$ satisfy $u_p\ge1-N^{-2}$. Indeed the largest witness plaquette angle is $2\pi/N^2$ and the half trace changes by at most $4r$, so $1-u_p\le2\pi^2/N^4+4r<N^{-2}$. Scalar half traces are invariant under changes of the starting vertex by cyclic permutation and under inversion. Each other lift has the form $zU$ with independent link variables $z_\ell\in\{1,-1\}$ under fiber Haar measure. Its negative plaquettes form the support $F$ of the multiplicative coboundary $(dz)_p=\prod_{\ell\in\partial p}z_\ell$. Each realizable $F$ has exactly $|\ker d|$ lifts. By [the physical action, equation (1)](../../../../stage30_20261124/wilson/ward/current_and_ward.md), its weight relative to $F=\varnothing$ is

$$
 \exp\!\left(-2\beta\sum_{p\in F}u_p\right)\le
 \left(N^{-8+8/N^2}\right)^{|F|}.
$$

The full adjoint Wilson matrix, its Pfaffian and its mass derivative agree on every lift. If $F=\varnothing$ all four leaves of each fundamental clover also agree with those at $U$. Thus every flat lift gives exactly the same six Ward rows, including lifts with nontrivial central holonomies. Two representatives belonging to the original tube have positive half traces and therefore differ by a flat sign configuration.

At each cube the six face signs multiply to one. Equivalently $F$ is a closed dual plaquette chain over the field of two elements. Components joined by common dual edges are separately closed. The four edges of a chosen face need four distinct additional faces because two distinct elementary faces share at most one edge for $N\ge36$. A closed component with fewer than $N^2$ faces has even cardinality. Indeed project it, as a cubical chain modulo two, onto any one of the six coordinate two-tori. Only the parallel plaquettes survive the projection. Its projected two-cycle is either zero or contains all $N^2$ plaquettes since the two faces at each edge have equal coefficients. The latter is impossible by size, so every projected plaquette receives an even number. Summing over the six orientations gives even cardinality. Thus every nonempty closed component has at least six faces.

There are $6N^4$ choices of a rooted dual face. Each has at most $4(6-1)=20$ neighbors. Each connected set of $l$ faces through that root has a rooted ordered spanning tree, with at most $4^{l-1}$ tree shapes and at most $20^{l-1}$ embeddings per shape by recording neighbor choices. Dropping component disjointness and exactness in the upper bound, the sum over nonempty exact sets is bounded by the product of $1+(N^{-8+8/N^2})^{|C|}$ over all connected closed face sets $C$, minus one. The normalizing sum includes the empty set with relative weight one. With $q=80N^{-8+8/N^2}$ this proves

$$
 \Pr(F\ne\varnothing\mid\operatorname{Ad}U)
 \le \exp\!\left(\frac{6N^4}{80}\frac{q^6}{1-q}\right)-1
 \le 2^{42}N^{-44}.
$$

For the last inequality, $8\log N/N^2$ decreases from its $N=36$ value below $\log(9/8)$. Hence $q\le90N^{-8}<1/2$ and the exponent is at most $(12/80)90^6 N^{-44}<2^{37}N^{-44}<1/2$. For $0\le x\le1/2$, $e^x-1\le2x$.

**Two full histories.** For each history one may condition on any prescribed extensive word of fixed edge-disjoint terminal plaquette class bits in [the October observation theorem](october_class_bits.md), with integer frequency parameter at least $\lceil8+2z+40\log_2 N\rceil$ at final stiffness $z$. The original October likelihood for a word of $K$ bits lies within $2^{-K}(1\pm2^{-53}N^{-316})$ uniformly in the fundamental representative. The product of the two likelihoods has supremum-to-infimum ratio below two on every joint fiber. Conditional on the two projected histories, Wilson center laws are initially independent, so the probability that either lift has a negative plaquette is at most $2^{44}N^{-44}$ even after both observations. This bound remains valid after integrating the projected links with their positive physical marginal and the additional projected weight.

At any center lift, the color vector of a fundamental leaf acquires only that leaf's sign. At a witness, each spatial $12$ leaf has vector norm $\sin(2\pi/N^2)$, other spatial leaves have zero vector and each electric leaf has vector norm at most $\varepsilon$. Displacement by $r$ changes each leaf vector by at most $4r$. Equation (4) of the current source gives one half of the sum of the four leaf vectors in each plane in the original generator basis, up to the common orientation sign. Consequently the pointwise source, $\chi$ sink and $S_0$ sink have norm bounded by $4\pi N^{-2}+6\varepsilon+48r\le16N^{-2}$. The $T_0$ mixing sink contains only the three electric planes and has norm $\le6\varepsilon+24r\le 2^{-20}N^{-3}$. The spatially summed sink uses its respective bound multiplied by $N^{3/2}$. These inequalities retain the original point source. [Current and mixing rows](../../b08_actual_tuning_20261128/tuning/sources/original_condition.md)

Write $E=|\log(1+m)|$. The weighted inverse-block bound $2^{14}N$ and squared-inverse bound $2^{28}N^3$ in the rotating-flux review apply unchanged on every lift. Use a factor four for the spin trace and $e^E<2$ for a centered slice shift. For $i=1,2$, this gives

$$
 |s_i|,|c_i|\le 2^{25}N^{-3/2}e^{-Et},\qquad
 |\tau_i|\le 2N^{-5/2}e^{-Et}.
$$

The same right sides multiplied by $2^{14}N^2$ bound the respective derivatives in $m$ by $\partial_mD_W^{-1}=-D_W^{-2}$. Each ordered two-history kernel $K$ among $D=c_1\tau_2-c_2\tau_1$ and $P=s_2\tau_1-s_1\tau_2$ therefore satisfies

$$
 |K|\le2^{27}N^{-4}e^{-2Et},\qquad
 |K'|\le2^{42}N^{-2}e^{-2Et}.
$$

These estimates include the constant rotating-orbit values $K_*$. Let brackets denote the normalized law including both actual positive Pfaffians. On the all-flat event use the pointwise tube errors $2^{74}N^7r e^{-2Et}$ and $2^{90}N^9r e^{-2Et}$ for $K$ and its derivative. On the complementary event bound differences by twice the displayed absolute bounds. Its probability is at most $2^{44}N^{-44}$, hence

$$
 \begin{split}
 \langle|K-K_*|\rangle &\le
  (2^{74}N^7 r+2^{72}N^{-48})e^{-2Et},\\
 \langle|K'-K_*'|\rangle &\le
  (2^{90}N^9 r+2^{87}N^{-46})e^{-2Et}.
 \end{split}
$$

The derivative of a normalized bracket adds the covariance with the sum of the two one-history log-Pfaffian derivatives. That sum has absolute value at most $24N^5$. Subtracting the deterministic $K_*$ inside the covariance bounds it by $48N^5\langle|K-K_*|\rangle$. Divide by $|D_*|\ge2^{-48}N^{-10}e^{-2Et}$ from the rotating-flux review. For either kernel the two resulting error bounds are

$$
 \frac{|\langle K\rangle-K_*|}{|D_*|}
 \le \eta_0=2^{120}N^{-38}+2^{-278}N^{-23},\qquad
 \frac{|\langle K\rangle'-K_*'|}{|D_*|}
 \le \eta_1=2^{128}N^{-33}+2^{-260}N^{-18}.
$$

Indeed the rare-event contribution to the latter bound is at most $2^{135}N^{-36}+2^{126}N^{-33}$, with $N^3\ge2^9$. The fixed tube contributes at most $2^{-262}N^{-21}+2^{-272}N^{-18}$.

Both $D_B,D_E$ in the reference determinant $D_*=D_B+D_E$ are negative. For the thermal kernels $g,|f|$ the absolute logarithmic derivative is bounded by $4N$, and for each $-A,-B$ in the rotating-flux formulas it is at most two. Each positive term of $-D_B,-D_E$ therefore has absolute logarithmic derivative at most $8N+2$. Their sum satisfies $|D_*'|\le10N|D_*|$. Put $M_*=P_*/D_*$. One has $|M_*|<1$, $2/3<M_*'<3$, $M_*(0)=0$. In particular $\langle D\rangle<0$ and $|\langle D\rangle|\ge(1-\eta_0)|D_*|$. The quotient rule applied to $\langle P\rangle-M_*\langle D\rangle$ yields

$$
 \left|\frac{\langle P\rangle}{\langle D\rangle}-M_*\right|
 \le4\eta_0,\qquad
 \left|\partial_m\frac{\langle P\rangle}{\langle D\rangle}-M_*'\right|
 \le4\eta_1+82N\eta_0.
$$

For the second bound use $|\langle D\rangle'/\langle D\rangle|\le2(10N+\eta_1)$, $\eta_1<1/2$ and $N\ge36$. Already $N\ge32$ gives $4\eta_0<2^{-65}$ and $4\eta_1+82N\eta_0<2^{-33}$. At the cap endpoints $|M_*|\ge(2/3)/2592$. The observed ratio has opposite endpoint signs, derivative greater than $1/2$ throughout, and a unique zero with $|m_{\rm root}|\le8\eta_0$. Independent projected restrictions and observations give products of the separately integrated original one-history rows. Joint projected restrictions give the corresponding ordered two-history expectations.

**Exact terminal link observations of bounded total stiffness.** On history $h=1,2$ fix the values of $K_h$ distinct terminal links at stiffness $z_h\ge0$, with no further terminal observation. Given any tag and input, integrating out all other links leaves the product of the $K_h$ normalized translated one-link noises. At any prescribed unit quaternion $V$ each density is $\exp(z_h\langle V,Q\rangle)/Z(z_h)$ at its predicted quaternion $Q$, where $Z$ is the one-link Haar normalizer in this convention. It lies between $e^{-z_h}/Z(z_h)$ and $e^{z_h}/Z(z_h)$. The uniform bounds survive the tag average and every preceding normalized gauge step. The product likelihood over the two histories therefore has supremum-to-infimum ratio at most $C=\exp(2z_1K_1+2z_2K_2)$. These are pointwise density quotients, including fixed values of the entire terminal configurations when all links are selected. [Original noise-density formula](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/terminal_ward_sign.md)

For $z_1K_1+z_2K_2\le3\log N$ we have $C\le N^6$. Before observation the two-history rare-event probability is at most $2^{43}N^{-44}$ on every joint fiber. After observation its bound is at most $C$ times this. In the preceding bounds one may multiply both $\eta_0,\eta_1$ by $N^6$. For $N\ge32$, directly using their displayed powers gives $4N^6\eta_0<2^{-35}$, $N^6\eta_1<1/2$ and $N^6(4\eta_1+82N\eta_0)<1/16$. Hence the denominator stays negative, the ratio has derivative greater than $1/2$ and its unique root satisfies $|m_{\rm root}|\le8N^6\eta_0$. This also covers any fixed terminal volume and fixed finite stiffness once the stated inequality holds.

The unrestricted adjoint histories outside the projected tube are still present in the physical ensemble. Their contribution to the unconditioned Ward sign remains open. For exact terminal link outputs with larger total stiffness, this contrast estimate can exceed the proved margin. Additional Map 1.5.0 credit is zero.
