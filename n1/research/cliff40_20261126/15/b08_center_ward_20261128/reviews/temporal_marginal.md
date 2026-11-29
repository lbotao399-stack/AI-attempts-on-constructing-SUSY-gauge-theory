# Independent review of the Wilson marginal at prescribed temporal links

Human operator Li Botao. Independent AI reviewer OpenAI Codex, scope_review, 29 November 2026 in Los Angeles. Wilson–Majorana B08.3, issue 149. Packet input `f921744`, October source `5c12a45b9af8253e236a7a7b3513906907ccb7db`. Fix every temporal fundamental link arbitrarily; all spatial links keep their original conditional Wilson weight. Write $F_k$ for the full complementary $2k$-gluino comass, the product of the largest $6N^4-k$ singular pairs of the Wilson operator. In particular $F_0=|P_m|$, where $P_m$ is the oriented Pfaffian at bare mass $m$. Let $Z_{F_k}$ and $Z_m$ denote the integrals of $F_k$ and $P_m$, respectively, over the unfixed spatial links against their unnormalized Wilson weight. The mass, cutoff and fixed temporal field are implicit in these integrals.

**Existence of the conditional law.** At every site set the three spatial links to the [Hurwitz fixture's spatial quaternions](../physical_period/certify_check.py), in order $(1,-1,1,1)/2$, $(1,1,-1,1)/2$, $(1,1,1,-1)/2$. I evaluated their ordered positive plaquette commutators in the planes $12,13,23$; the results are the quaternion units $j,-i,k$. The corresponding adjoint half-turns have common stacked Gram matrix

$$
 \sum_{\substack{p=12,13,23\\\mathrm{spatial\ planes}}}
       (R_p-I)^T(R_p-I)=8I_3 .
$$

A four-edge telescoping estimate bounds the sum of squared plaquette displacements by four times the squared covariant edge differences summed along all the faces. Each spatial bond is counted four times in the periodic lattice. As the scalar Wilson energy is one half the sum of the squared differences, the spatial part of $\operatorname{Re}D_0$ on this witness is at least $8/32=1/4$ for every $N\ge36$. The temporal part is nonnegative for every temporal link choice and retains its antiperiodic seam. Thus $D_m$ is invertible on the witness everywhere on $|m|\le1/2592$ and its oriented Pfaffian is positive by continuation to positive mass. Every $F_k$ is strictly positive there and on a spatial open neighborhood. This proves $Z_{F_k}>0$ at every temporal assignment, including those with exceptional holonomy.

**Local probability at fixed temporal field.** Set $D=18\beta+24$. The [planar one-link evaluation theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/planar_wilson_link_density.md) bounds the density of the transported adjoint unit vector by $D$ under the full conditional comass law, with all other fine links fixed. Temporal plaquettes enter the staple and respect its norm bound of six. The [joint spatial cap proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/joint_spatial_plaquette_caps.md) uses three private spatial links. With $s_x$ the least singular value of the three stacked forward spatial plaquette rotations minus identity, it gives

$$
 \Pr_{F_k}(Ds_x^2\le t\mid\text{exterior of the private spatial links})
 \le At^2,\qquad A=27/32.
$$

Conditional estimates on a zero-normalization exterior are used in their undivided integral form or only almost surely inside this spatial integral. No exceptional *temporal* assignment is discarded, by the preceding witness. Write $a=A^{-1/2}$ here for the cap parameter and $Y_x=\min(a,Ds_x^2)$. Integrating the bound gives conditional mean at least $2a/3$. For $q$ tests in one spatial parity class with disjoint private edges, condition on each exterior in turn. Other tested variables are measurable there, including those at different time slices. Hoeffding's bounded-variable inequality bounds the conditional mean of $e^{-u(Y_x-2a/3)}$ by $e^{u^2a^2/8}$ for $u\ge0$. Iteration and optimization give probability at most $e^{-2qz^2/a^2}$ for average less than $2a/3-z$. No factorization of the Wilson or comass weights is assumed.

**A bad box determined entirely by spatial links.** Partition the four-torus into open boxes of side lengths in $[L,2L]$. Write $v$ for a box volume, let $d=(2a/3-4z)/(32D)$ and take $L=\lfloor cz/\sqrt d\rfloor$ with $c>0$ small depending on $a$. Test every time slice in each box and omit the three upper spatial boundary layers from its forward plaquette tests. If the internal four-dimensional covariant Neumann half-Laplacian has a normalized mode of energy at most $d$, the scalar site length $f$ has Neumann energy at most $d$, independently of all temporal transports. Scalar Poincaré on the four-dimensional rectangle gives $\sum_{x\in B}(f_x-\bar f)^2\le2L^2d$ in counting measure. Hence $\sum_{x\in B}|f_x^2-v^{-1}|\le4L\sqrt d$. Every internal spatial bond belongs to at most four tested plaquettes. Telescoping therefore gives $\sum_{x\ {\rm tested}}s_x^2 f_x^2\le32d$. Extending $Y$ by zero on the untested boundary gives

$$
 v^{-1}\sum_{x\in B\;\mathrm{sites}}Y_x\le32Dd+4aL\sqrt d\le2a/3-3z .
$$

The untested fraction is at most $3/L$. Provided $L^{-1}=o(z)$ (also valid for fixed small $z$ as $D$ grows), the average over tested sites is below $2a/3-z$. Define this latter event to be a bad box. The contrapositive yields an energy larger than $d$ on every nonbad box for **every** assignment of temporal links. Within an open box use the eight spatial coordinate parities, taking parity of its internal integer coordinates also on an odd-period torus. Each class has at least $v/16$ tested sites eventually. Different times use disjoint spatial edges; the test cubes on the same slice in each class have disjoint edges. Union over the eight classes gives a bad-box probability at most $8e^{-c_a v z^2}$. Union over at most $N^4$ boxes bounds the probability of any bad box by

$$
 \delta_N=8N^4 e^{-c_a L^4 z^2}
$$

under every original $F_k$ law, uniformly in all fixed temporal links. This extends the [three-dimensional integrated box test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/mean_spatial_plaquette_gap.md) by using temporal covariant energy only for the Neumann estimate; every private link in the probability argument remains spatial.

**Signed restoration.** Set $h=m+d>0$. On the all-good event the original scalar part is bounded below by $d$ after discarding nonnegative crossing bonds, so $P_m>0$ and $F_k\le h^{-k}P_m$. Under $F_0$ the negative Pfaffian configurations have probability at most $\delta_N$. Under $F_k$ its own all-good set carries at least $1-\delta_N$ of its total integral. For $\delta_N<1/2$ this proves at each prescribed temporal field

$$
 0<(1-2\delta_N)Z_{F_0}\le Z_m\le Z_{F_0},
 \qquad \frac{Z_{F_k}}{Z_m}\le
 \frac{h^{-k}}{(1-\delta_N)(1-2\delta_N)} .
$$

Take $\beta/\log N$ tending to a finite positive constant. For $z=B D^{-1/6}$, $L^{-1}/z\to0$, and $L^4 z^2\ge c'_a B^6D$ for all sufficiently large $N$. Given $p>0$, a fixed sufficiently large $B$ makes $\delta_N\le N^{-p}$. The retained margin $h\ge z/(32D)$ holds on

$$
 -\frac{a}{48D}+\frac{5B}{32}D^{-7/6}\le m\le0.
$$

For each fixed $0<u<a/48$, choose $z$ small and fixed so $h\ge c_u/D$ throughout $-u/D\le m\le0$. Then $L^4z^2\ge c_uD^2$, and $\delta_N\le e^{-c'_u\beta^2}$ eventually. The [exact squared-chord area](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/near_threshold_spatial_box_comparison.md) even allows $A=3(5/2+\pi/(2\sqrt3))/16$ in all these formulas by the same two spatial private-link density bounds. The earlier positive forced-box estimates use the smaller $6\beta+8$ in a different measure. The present conditional estimate directly uses the unmodified absolute comass at every frozen temporal field.

At $m=0$ the Pfaffian is nonnegative everywhere by positive-mass continuity. With the strictly positive spatial witness this makes the signed conditional vacuum strictly positive at $m=0$ for every temporal assignment. At fixed $N,\beta$ continuity and compactness of all temporal links extend this positivity to some common neighborhood in $m$. A witness with positive Pfaffian throughout the full fixed cap does not by itself extend signed conditional integral positivity to the entire cap. The proved shrinking interval eventually excludes the prescribed fixed negative endpoint. The thermal marginal and comass bounds give no orientation for either complete two-history Ward endpoint integral. Additional Map 1.5.0 credit is zero.
