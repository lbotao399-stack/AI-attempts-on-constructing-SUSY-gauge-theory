# A uniform lower bound on the signed one-step thermal mass shift

Under the hypotheses of [the full scalar root theorem](one_step_mass.md), write $m_*(g,q)$ for the unsubtracted thermal scalar zero at the identity retained gauge connection. There are constants $c,C>0$ independent of the compatible periods and mass such that, for all sufficiently small $g$ and all the allowed $q$ for which that theorem gives the root,
$$
 c(g^2+1-\cos q)\le -m_*(g,q)\le C(g^2+1-\cos q).
$$

## Two plaquettes under the full lifted law

At every fine site $x$ use the two forward plaquettes in coordinate planes $01$ and $23$. They use disjoint oriented links. In the plaquette of directions $\mu<\nu$, there is always a non-tree edge. Write $r_\nu$ for the offset of $x$ in its length-three cell. For $r_\nu=2$ the $\nu$-edge starting at $x+\hat\mu$ crosses the cell boundary. For $r_\nu<2$ the $\mu$-edge starting at $x+\hat\nu$ has a nonzero offset in the later direction $\nu$, so lies outside the ordered tree. This argument includes periodic wraparound.

Write $s_x$ for the smallest singular value of the vertical stack of the two matrices $\operatorname{Ad}U_p-I$. The complete [finite-cell Gaussian marginal bound (6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/integration/curved_compact_marginals.md) on this coarse background has stationary center zero. In the scaled principal variables $\phi_e=u_e/g$, the joint law of the mutable links of the two plaquettes is dominated by $D$ times independent centered Gaussian three-vectors with covariance $\sigma^2 I$, where
$$
 \alpha=(61344\pi^2)^{-1},\qquad \sigma^2=(2\alpha)^{-1},\qquad
 D=\max\{1,e^{\delta_R}[(\pi/\alpha)^{3/2}/(16\pi^2)]^{244}\}^{8}.
$$
Indeed, cover these at most eight links by their at most eight coarse cells. In (6) bound the shifted Haar density (1) by $(16\pi^2)^{-1}$ per three-vector, normalize the Gaussian over the 244 mutable links per cell, and integrate the unused coordinates. This is an upper bound for a marginal of the actual normalized positive lifted measure, including the Pfaffian and every normalized 81-path kernel.

For each of the two plaquettes write $c_p$ for the oriented sum of its mutable Gaussian link vectors. Fixed forest links contribute zero. The vectors $c_{01},c_{23}$ are independent and isotropic, each with component variance between $\sigma^2$ and $4\sigma^2$. The linearized adjoint plaquette rotation is, up to common sign convention, the cross-product matrix $[c_p]_\times$. Let $s^{(1)}$ be the smallest singular value of the vertical stack of these two matrices. On $s^{(1)}\le d$ choose a real unit vector whose two cross products have lengths at most $d$. Take the longer of the two $c_p$ and orient its unit axis $n$ toward this vector. The distance between the vector and $n$ is at most $\sqrt2 d/|c_p|$. The perpendicular projection of the other $c_{p'}$ onto $n^\perp$ thus has length at most $(1+\sqrt2)d$. Union over the two choices of longer vector and drop this ordering restriction in each term. Conditional on the axis from the designated vector, the other projection is a two-dimensional centered isotropic Gaussian. The squared radial distribution gives
$$
 \mathbb P_{\rm Gauss}(s^{(1)}\le d)
 \le 2\big[1-e^{-(1+\sqrt2)^2 d^2/(2\sigma^2)}\big]
 \le 9 d^2/\sigma^2.                                                \tag{1}
$$

Retain the original ordered rotation product around each plaquette. At a real parameter $t$ replacing the physical $g$, the norm of its second derivative is at most $S_p^2$, where $S_p$ is the sum of the norms of the four Gaussian link vectors (zero for forest links). This follows by differentiating the four real orthogonal matrix exponentials in place; their operator norms are one and that of their generator is $|\phi_e|$. Hence
$$
 |s_x/g-s^{(1)}|\le (g/2)(S_{01}^2+S_{23}^2).
$$
Under the dominating Gaussian, $\mathbb E S_p^4\le4^3\cdot4\cdot15\sigma^4=3840\sigma^4$. Chebyshev's inequality and (1), at $d=2h$, imply
$$
 \mathbb P_m(s_x\le hg)
 \le D\left(36h^2/\sigma^2+3840\sigma^4g^2/h^2\right).             \tag{2}
$$
Choose $h^2=\sigma^2/(144D)$ and take $15360D\sigma^4 g^2\le h^2$. Then (2) is at most $1/2$ for every site, uniformly on the signed interval.

## From local color rotations to the mass

For every realization, summing the two transported plaquette telescopes over all fine sites gives
$$
 \sum_{x\;{\rm sites}}s_x^2\|W_x\|_{\rm HS}^2
 \le 8\sum_{e\;{\rm fine\ edges}}\|\nabla_e W\|_{\rm HS}^2
 =16\langle W,H_0W\rangle_{\rm HS}.
$$
Here $H_0=\operatorname{Re}D_W(0)$. Each plaquette has four hops and each oriented link occurs in exactly two of the chosen plaquettes on the torus. The spin seam cancels around each plaquette. The inequality holds componentwise for complex spinors and for every column of $W$.

At the root let $W=GQ^\dagger J_q$, $W_0=G_0Q^\dagger J_q$ and let $P$ be the random sitewise orthogonal projection onto the sites with $s_x>hg$. Equation (2) implies $\mathbb E\|PW_0\|_{\rm HS}^2\ge\|W_0\|_{\rm HS}^2/2$ without independence between sites. The exact resolvent identity $W-W_0=-G\Delta W_0$ and (2) of the root theorem give
$$
 \big(\mathbb E\|W-W_0\|_{\rm HS}^2\big)^{1/2}
 \le 8M\sqrt{C_u}\,g\|W_0\|_{\rm HS}.
$$
Further restrict $8M\sqrt{C_u}\,g\le1/4$. The triangle inequality in probability times fine Hilbert space gives
$$
 \mathbb E\|PW\|_{\rm HS}^2\ge (1/\sqrt2-1/4)^2\|W_0\|_{\rm HS}^2,
 \qquad \mathbb E\|W\|_{\rm HS}^2\le (5/4)^2\|W_0\|_{\rm HS}^2 .
$$
The deterministic vector $W_0$ is nonzero. The positive quotient for $-m_*$ in the root theorem now yields
$$
 -m_*\ge {h^2g^2\over16}{(1/\sqrt2-1/4)^2\over(5/4)^2}
 \ge {h^2g^2\over256}.                                             \tag{3}
$$
No independence between $W$ and $P$ was used. From $|F_0(m_*,q)|\le C_1g^2$ and $|\partial_m F_0|\le3+90/2592<4$ one also obtains $1-\cos q\le C_1g^2+4|m_*|$. Combining this with (3) proves the asserted two-sided estimate, with $c=[4+256(1+C_1)/h^2]^{-1}$. On $g_N^2=K/\log N$, $q=3\pi/N$, the unsubtracted one-step root has magnitude between positive constants times $1/\log N$. The constants here do not compare its location with the endpoint of the absolute unlifted source wedge.
