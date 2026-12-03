# Counting heavy Wilson modes in disjoint cubes

Wilson–Majorana B08, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Human operator Li Botao, OpenAI Codex. Use the original thermal Wilson matrix $D_{-1/2}$ and the source borders of the [November QCD reduction](heavy_patch_reduction.md). The [chiral SU(5) marked construction][marked] keeps the same history underneath every marked coefficient. All estimates below use the links of the history on which the mark is evaluated.

## Counting pairs on one field

Take input cubes of $L$ consecutive sites per axis, with at least one vacant layer between consecutive interiors on the periodic lattice. The one-hop output halos can meet. In $D_{-1/2}^\dagger D_{-1/2}$ the same-axis product is $K_\mu^\dagger K_\mu=I$. Thus its off-diagonal displacements have magnitude one on at most two distinct axes. Two different interiors are separated by at least two steps in a single coordinate. Their images under $D_{-1/2}$ are orthogonal. A thermal seam within one cube can be moved to its outside by a scalar sign on sites.

Let $H=\gamma_5D_{-1/2}$. Its Hermitian charge-transpose relation is $H^T C\gamma_5=C\gamma_5 H$, with $C\gamma_5$ skew unitary. The sitewise antiunitary $v\mapsto(C\gamma_5)^{-1}\bar v$ squares to $-I$ and commutes with $H$. A unit trial $v$ and its image under this antiunitary are orthogonal. Their images under $H$ have the same norm and are orthogonal by the same skew identity. Hence $k$ distinct cubes with squared Rayleigh quotients strictly below $t$ force at least $2k$ global squared singular values below $t$.

For an undivided cofactor with $2r$ orthonormal source columns, complete the columns to a unitary frame in the bordered Pfaffian. Congruence by the conjugate frame reduces its absolute value to the Pfaffian modulus of a complementary compression of $CD_{-1/2}$ of dimension $12V-2r$, where $V=N^4$. The trial subspace intersects its input space in dimension at least $2k-2r$. Output compression contracts norms. Since $\|D_{-1/2}\|\le15/2$ and the square of a Pfaffian is its determinant, the cofactor obeys
$$
 |\text{cofactor}|\le (\sqrt t)^{(k-r)_+}(15/2)^{6V-r-(k-r)_+},
 \qquad 0<t<(15/2)^2 .
$$
Here $(k-r)_+=\max(k-r,0)$. The normalized charge Pfaffian has modulus one. General source columns contribute their exterior Gram volume. In particular one gluino contraction can remove at most one of the certified low pairs. The bound acts on each term before the two independent Ward integrations.

## Four local trial spins

Use constant adjoint half turns $R_1,R_2$ on two spatial axes. Their unit color axes have inner product $3/4$. The remaining two links are identities. On their common three-dimensional color space each half turn is twice the orthogonal projection on its axis minus the identity. The normalized sum of the two axes is an eigenvector of $R_1+R_2$ with eigenvalue $3/2$. Including both identity directions gives $7/2$, the Wilson diagonal at mass $-1/2$.

Use the product of the four normalized first Dirichlet sine functions on the cube, extended by zero, times that color vector and any constant spin. A one-step shift has overlap $c=\cos(\pi/(L+1))$ with the original one-dimensional sine, in either direction. Distinct-axis overlaps factor. Each $R_\mu$ is real symmetric, hence after taking the sine inner product each linear $K_\mu$ is $cR_\mu$ on color and the identity on spin. Each crossed ordered product $K_\mu^\dagger K_\nu$ gives $c^2 R_\mu R_\nu$ for $\mu\ne\nu$. Summing the ordered products uses $(\sum_{\mu\;\mathrm{axes}}R_\mu)^2-4I$. The squared quotient on this entire four-spin subspace is exactly
$$
 (7/2)^2+4-2c(7/2)^2+c^2[(7/2)^2-4]
 =(7/2)^2(1-c)^2+4(1-c^2).                                      \tag{1}
$$

For $0<t\le1/8$ take $L+1=\lceil16/\sqrt t\rceil$. The inequalities $1-\cos x\le x^2/2$, $\sin^2x\le x^2$ and $\pi^2<10$ put (1) below $t/4$. Allow every fundamental link touching the input cube to vary in stereographic coordinates of radius $\sqrt t/64$ about its displayed lift. A chart point of radius $s$ has unit-quaternion chord $2s/\sqrt{1+s^2}\le2s$, hence adjoint operator chord at most $4s$ by conjugation. In one Wilson direction the two projected spin images and inputs are mutually orthogonal. The rectangular perturbation norm over four directions is at most $16s\le\sqrt t/4$. Each successful cube still supplies four squared singular values below $t$, collectively across all successful cubes.

## Conditional probability in the physical modulus

Freeze all links except one. A matrix entry on this bond is quadratic in its unit quaternion. Every term of the vacuum Pfaffian or of a bordered Pfaffian with fixed source columns uses at most twelve entries of this bond, since each consumes two of its twenty-four endpoint coordinates. Its dependence on the free quaternion is a polynomial restricted to the unit sphere of degree at most 24. The same bound holds with the other history frozen for linear combinations of such cofactors. For link-dependent source insertions use cubes avoiding their link support or include their additional polynomial degree.

For normalized Haar measure and any such polynomial $f$, the integral of $|f|$ in a stereographic ball of radius $s\le1$ is at least $c_{24}s^{51}\int|f|$, for a positive constant $c_{24}$ independent of the center and coefficients. Indeed the chart is $(1-|x|^2,2x)/(1+|x|^2)$ followed by a unit quaternion rotation. The polynomial in the chart is $Q(x)/(1+|x|^2)^{24}$ with $\deg Q\le48$. Haar density is a constant times $(1+|x|^2)^{-3}$. On the unit ball, integration of $|Q|$ is a norm on this finite-dimensional coefficient space and bounds its coefficient sum from below by a fixed positive multiple. Apply this to $Q(sx)$ and rescale volume. Each coefficient costs at most $s^{48}$ in the lower bound. The coefficient sum for $Q$ bounds $\sup |f|$, since $|x|^j\le(1+|x|^2)^{24}$ for $0\le j\le48$. This proves the stated exponent.

Each link belongs to six plaquettes. The oscillation of their Wilson energy is at most 12. Its normalized conditional probability in the original pure law, or in the law with density proportional to $e^{-\beta E}|f|$, is therefore at least $c_{24}s^{51}e^{-12\beta}$ on this cap. For the modulus law the full cofactor must have nonzero integral. Exterior configurations with identically zero conditional density have zero marginal weight.

There are $4(L+1)L^3$ links touching a cube. Iterated conditioning gives the following bound even after conditioning on the exterior links of that cube:
$$
 p=\left[c_{24}(\sqrt t/64)^{51}e^{-12\beta}\right]^{4(L+1)L^3}.
$$
Take $c_{24}\le1$. For $N\ge2(L+1)$ use $M=\lfloor N/(L+1)\rfloor^4$ disjoint cubes of the indicated spacing. Their link sets are disjoint. After exposing the previous cubes each conditional success probability is at least $p$. Coupling the successive Bernoulli decisions to independent uniform variables makes their count dominate a binomial variable with parameters $M,p$. Consequently, with $n_{<t}$ counting the original squared singular values strictly below $t$ with complex multiplicity,
$$
 \mathbb E\,n_{<t}\ge4Mp,\qquad
 \Pr(n_{<t}<4j)\le
 \sum_{\substack{0\le i<j\\\mathrm{success\ counts}}}
 {M\choose i}p^i(1-p)^{M-i},\quad 1\le j\le M .
$$
At fixed positive stiffness and fixed $t$ this gives a strictly positive lower density as $N$ grows. At $\beta=4\log N$ the displayed $p$ depends on $N$. These are probabilities in the pure or absolute marked law. The sign of the integrated original Ward numerator at that stiffness is open.

[Certificate counts on archived physical fields](heavy_patch_measurements.md)

[marked]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
