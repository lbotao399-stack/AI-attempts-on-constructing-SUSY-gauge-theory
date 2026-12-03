# A finite polynomial certificate for the signed Ward numerator at the prescribed coupling

Fix the original period $N$, $t=N/3$, bare mass and $\beta=4\log N$. The target is the sign of $P=\widehat\tau_1\widehat s_2-\widehat\tau_2\widehat s_1$, where hats are the original unnormalized mixing-current and supercurrent readings. The two factors in each product are integrated on independent histories. For one history use normalized pure Wilson integration on the product of link groups. Its density relative to normalized product Haar is a positive constant times $e^{-V}$, where $V=\beta\sum_{\rm plaquettes}(1-q_p)$ and $q_p$ is the fundamental half-trace. Put the entire oriented Majorana cofactor and all clover, seam and spin factors into the marked polynomial. Its pure-Wilson expectation times the positive pure partition function is the original raw reading. This holds also at backgrounds with a Majorana kernel. Taking real parts of the integrands preserves the original real integrated readings. [Wilson action and insertions](../stage30_20261124/wilson/ward/current_and_ward.md) · [Earlier quadrature for the same sign](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/797a546db4b7c7a46ea5b65472019e02ac91849b/n1/research/openai_november_reproduction_20261201/majorana_elimination/running_stiffness_ward_cubature.md)

**The sign test.** On each link let $X$ range over its three invariant derivatives in the project's generators $-i\sigma_j/2$, where $\sigma_j$ are the Pauli matrices. At a **fixed** cutoff a real marked polynomial $F$ has strictly negative Wilson expectation if and only if there are rational polynomial multipliers $h_X$ in the real quaternion coordinates and a rational $\epsilon>0$ such that on the whole product of unit three-spheres

$$
F-\sum_{\substack{X\\\mathrm{link\ generators}}}(Xh_X-h_X XV)\le-\epsilon .
\tag{1}
$$

For a positive mean use $-F$. Typical inputs have exponentially many Grassmann coefficients before contraction. The test gives a complete fixed-cutoff criterion. Its degree and cost need a separate bound as $N$ grows.

**Proof.** Integration by parts in product Haar gives $\langle Xh-hXV\rangle=0$ for the normalized pure Wilson expectation $\langle\cdot\rangle$. Conversely, $(F-\langle F\rangle)e^{-V}$ has Haar mean zero. Approximate it uniformly by a polynomial and subtract the polynomial's Haar mean. Every such centered polynomial $p$ equals $\sum_X X^2 u$ for some polynomial $u$. Indeed use the restricted polynomials through the degree of $p$ on the compact link product, with their Haar inner product. Every $X$ preserves this finite-dimensional space and is skew-adjoint. The kernel of $\sum_X X^2$ consists of constants, since all link derivatives vanish there and the link product is connected. Its range therefore contains $p$.

For this $u$, use $e^V Xu$ as the multiplier for derivative $X$. Their weighted divergences sum exactly to $e^V p$. Multiplication by $e^V$ is bounded at the fixed cutoff. Polynomial Taylor truncations of $e^V$ converge with one derivative on the link product. Finally approximate the finitely many real multiplier coefficients by rationals, uniformly with one derivative. The residual in (1) can therefore be made uniformly as close as desired to $\langle F\rangle$. A strictly negative value permits a strictly positive rational margin.

**One history suffices for each test polynomial.** Divide both raw reading columns $\widehat\tau,\widehat s$ by the same positive pure partition function. Their determinant still has the sign of $P$. It is negative exactly when some rational two-by-two matrix of strictly positive determinant maps the first column into the open $(+,+)$ quadrant and the second into the open $(+,-)$ quadrant. For the converse construction, send the two columns to $(1,1)$ and $(1,-1)$ by the unique real linear map. Its determinant is positive, and sufficiently close rational matrices preserve all four signs. Apply (1) to the four resulting linear combinations of the **one-history** original marked polynomials. Their integrated signs certify the two-independent-history determinant. No positive-semidefinite condition is imposed on the signed Majorana functional. For the rational mass $-1/2$ all input coefficients are computable reals, including $\log N$. At a fixed cutoff an everywhere strict inequality can be certified by interval evaluation on successively subdivided quaternion-coordinate boxes meeting the spheres. Compactness and the strict margin ensure eventual separation. This is an alternative to directly resolving a small difference of two products by cubature.

**An exact certificate at the running coupling.** Fix a link and write $B$ for the sum of its six incident fundamental plaquette half-traces and $L$ for the norm of the sum of their six oriented unit staple quaternions. Each staple uses the other three links of its plaquette. In quaternion coordinates $B$ is the Euclidean pairing of the selected unit link with this sum after orienting all six terms consistently. Applying the native generators gives

$$
4\sum_{\substack{X\\\mathrm{selected\ link}}}X^2B=-3B,\qquad
4\sum_{\substack{X\\\mathrm{selected\ link}}}(XB)^2=L^2-B^2,\qquad
XV=-\beta XB .
$$

Let $b$ be the positive root of $\beta b^2+3b=36\beta$. Completing the square gives the pointwise identity

$$
(3+2\beta b)(b-B)=
4\sum_{\substack{X\\\mathrm{selected\ link}}}
\big[X^2 B-(XB)XV\big]
+\beta\big[(B-b)^2+36-L^2\big].
\tag{2}
$$

The last difference $36-L^2$ is the sum of the fifteen squared pairwise distances of the six unit staples. The correction polynomial is nonnegative for every link exterior. Thus $\langle B\rangle\le b$. On the isotropic periodic pure Wilson torus each plaquette has the same mean. At $N=36$, $\beta=4\log36<44/3$, since the exponential series at $11/3$ through degree seven exceeds 36. At $b=59/10$ one has $(44/3)(36-b^2)<3b$, so the actual root is strictly smaller than $59/10$. Hence

$$
\langle1-q_p\rangle\ \ge\ 1-b/6\ >\ 1/60 .
$$

The same bound admits rational multipliers at this logarithmic coupling. Let $r=59/10$, use $\beta\le44/3$ and $L^2-B^2\ge0$. In (1) for $F=B-r$ take $h_X=-(60/2641)XB$ on the selected link and zero elsewhere. Completing the square with the upper coupling leaves the additional nonnegative term $(44/3-\beta)(L^2-B^2)$. Since $3+2(44/3)r=2641/15$ and $3r-(44/3)(36-r^2)=37/150$, the residual is at most $-37/26410$. Thus at the stated cutoff $\langle1-q_p\rangle\ge1/60+37/158460$.

This expectation is for the full four-dimensional pure gauge measure underlying (1). Inserting a signed Majorana mark $F$ into (2) adds the exact contact $-4\sum_X\langle (XF)(XB)\rangle$ from integration by parts, while the square remainder is multiplied by $F$.

**A restriction on certificates for the physical numerator.** Each of the four one-history test polynomials is a linear combination of complete two-clover cofactor marks. At any flat gauge configuration both clovers vanish. Hence the polynomial and all its first derivatives vanish. A mixed second derivative can survive only if its two differentiated links hit opposite clovers in at least one summand. The source vertex layers are $-1,0,1$ and the union of centered sink layers is $t-2,\ldots,t+2$ in periodic time. At $N\ge36$ their least separation is $t-3$. This argument differentiates the undivided polynomial and includes singular Majorana matrices.

In particular multipliers of the form $a_X F+\sum_Y b_{XY}YF$ with polynomial coefficients cannot give a strict global certificate if every allowed link pair misses at least one of the two clover supports in each summand. The residual would vanish on every flat configuration. For the two-history determinant polynomial all derivatives through total order three vanish at a pair of flat configurations, by the product rule. The restrictions concern these clover marks and this choice of multipliers.

There is an explicit polynomial correction on a portion of the full physical domain at $m=-1/2$, $\beta=4\log N$. For a one-history test polynomial choose a rational $M\ge1$ bounding $|F|$, for instance an upper bound on the sum of its absolute quaternion monomial coefficients. On one selected link use $h_X=-4M XB$ and take all other multipliers zero. Wherever $6-B\le9/(3+12\beta)$, the bound $L^2-B^2\le12(6-B)$ gives

$$
4\sum_{\substack{X\\\mathrm{selected\ link}}}
(X^2B-(XB)XV)\le-18+(3+12\beta)(6-B)\le-9.
$$

Thus the residual in (1) is at most $-8M$ there. Flip just the selected link to the center element $-I$ with all others at identity. All clovers vanish, $B=-6$, $L=6$, and the same residual equals $+18M$.

For a fixed incident plaquette with fundamental half-trace $q_p$, take instead $h_X=-4M q_p Xq_p$ on that link. The single-plaquette identity gives $4\sum_X(Xq_p)^2=1-q_p^2$ and $4\sum_X X^2q_p=-3q_p$. With $u=1-q_p^2$ the divergence times four is

$$
4\sum_{\substack{X\\\mathrm{selected\ link}}}
\big[X(q_p Xq_p)-(q_p Xq_p)XV\big]
\le -3+4u+6\beta\sqrt u .
$$

This follows by Cauchy–Schwarz and $L\le6$. For $u\le\min(1/8,1/(144\beta^2))$ the residual is at most $-M$, including every configuration of center-valued links. With all other links at identity and the selected link a trace-zero unit quaternion, $q_p=0$ and the two separated clovers cannot both be nonzero. Here the residual equals $+M$.

**Which link derivatives are needed?** For any fixed subset of active links, allow multipliers to depend on every link but only take divergences in the active directions. Then the infimum, over those rational polynomial multipliers, of the maximum residual in (1) equals precisely the **largest pure-Wilson conditional expectation of $F$ over all frozen exteriors**. Conditional integration by parts gives the lower bound on this infimum. For the upper bound replace $\langle F\rangle$ in the preceding proof by the normalized conditional expectation at each exterior. This is a continuous function of the exterior on a compact space, since the positive conditional partition function is continuous and has positive minimum. Approximate the resulting conditionally Haar-centered function uniformly by a polynomial and subtract its **active-link Haar mean at each exterior**, which preserves polynomiality and at most doubles the error. On any finite-degree space the kernel of the active-link Laplacian consists of polynomials independent of those links. The centered polynomial is orthogonal to this kernel. The same finite-dimensional inversion and rational approximation produce uniform approximation to the conditional expectation by residuals. This proves equality of the two extremal values.

If the active links miss the entire source clover support or the entire union of shifted sink clover supports, freeze the exterior to identity. Then $F$ vanishes identically throughout the active fiber. Its normalized conditional expectation is zero. Thus **no** strict certificate (1) using only those link derivatives exists, at any degree, even with globally dependent multipliers. In particular every single-link certificate fails for the complete separated physical marks at $t=N/3$, including $N=36$ at $K=1$. Even a choice meeting both time regions can fail. If the spatial links on both shifted sink slices $t-1,t+1$ are frozen to identity, all their magnetic clover insertions vanish. The exact identities $T_0=\gamma_0\chi^E$ and $S_0=\gamma_0(\chi^B-\chi^E)$ give $s_i=-\tau_i$ on this fiber. The two conditional columns are collinear. No orientation of them certifies strict negativity there.

**An exact reduction.** Conversely one can freeze all the links of any spanning tree without losing any sign information for these gauge-invariant one-history marks. Given two assignments to the frozen links, choose a site gauge transformation recursively from the tree root that carries one assignment to the other. The change of variables on the remaining links preserves product Haar, the periodic gauge action, the spin seam and the marked gauge-invariant integrand. The conditional numerator and partition function are constant on the tree-link assignments. Thus their ratio equals the full pure-Wilson expectation of the marked cofactor. The extremal criterion proves completeness with derivatives on just $3N^4+1$ links per history, since the periodic lattice has $4N^4$ links and $N^4-1$ tree edges. At $N=36$ this leaves 5,038,849 active links per history. The four one-history tests still require actual globally signed witnesses on the retained variables. The negative-endpoint inequalities remain open at the first prescribed period, and the score criterion requires coverage of every prescribed period.

The [exact replay](verify_fixed_coupling_sign.py) checks the pointwise identity on rational SU(2) links, the one-history orientation criterion, the exponential inequality and the rational plaquette bound.
