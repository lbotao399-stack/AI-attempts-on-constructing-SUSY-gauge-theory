# Electric and magnetic gluino-glue products at one physical source site

Li Botao, human operator. OpenAI Codex, calculation, continuing [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107) at [82252e4c][input]. Use the four-component dimensionless Majorana field and all four leaves of each clover in the [physical Ward prescription][ward]. Write $\chi^E$ and $\chi^B$ for its electric and magnetic portions. Each is the sum of $\Gamma_p F_p^a\lambda^a$ over its three ordered planes $p=(\mu,\nu)$, $\mu<\nu$, and the three colors, with $\Gamma_p=\gamma_\mu\gamma_\nu$. The adjoint spinor in this reading is $\bar\chi=\chi^T C$ for the original charge matrix $C$. At the **same site and time** form the ordered Grassmann product, including the contact in its joint coherent source map. Let $s(m)$ be the free thermal-seam Wilson propagator's infinite-volume scalar at zero displacement:
$$
 s(m)=\int_{[-\pi,\pi]^4}\frac{m+W}{(m+W)^2+\sum_{\mu\;\mathrm{axes}}\sin^2 k_\mu}\,
          \frac{d^4k}{(2\pi)^4},\qquad W=\sum_{\mu\;\mathrm{axes}}(1-\cos k_\mu).
$$
With $C_4$ the unweighted four-leaf coefficient in [the color-traced clover proof](four_leaf_electric_clover.md), the original signed ensemble satisfies for $X=E,B$ separately
$$
 \boxed{\quad
 \sup_{|m|\le1/2592}\left\|
 \beta\langle\chi^X(x)\bar\chi^X(x)\rangle_m
       -\frac{3 C_4}{4}s(m)I_4\right\|\longrightarrow0 .
 \quad}                                                             \tag{1}
$$
Here $\beta=4\log N$, $3\mid N$ and $N\ge36$. The vacuum is translation invariant. At a spatially averaged insertion of this local ordered product, separated by macroscopic guards from the outer broad physical currents, the same coefficient multiplies the unmarked outer reading in their scaled units. The two gluinos inside (1) stay at the curvature site. The earlier [joint microscopic theorem][old] covered spacetime gluino–curvature tensors in a negative interval shrinking to zero; the estimates here include the fixed negative endpoint and the original propagated outer histories.

## Two temporal slabs with the pins present

Fix a subsequence $m\to m_*$. On a single slab the [rooted electric calculation](rooted_electric_gluino.md) factors the two-row coherent expectation from every $\beta$-scaled quadratic electric leaf tensor after the specified color contraction. In the flat vacuum the ordered $\lambda^c\bar\lambda^d$ equals $\delta^{cd}s(m_*)I_4$: the sine terms of the inverse Wilson symbol integrate to zero. Thus the remaining color contraction uses the trace of the scalar curvature tensor with exactly its original color multiplicity. On a spatial slice the same assertion for any two spatial clover components follows directly from the pure rooted CAR state and fixed-block averaging. The eight participating $\sqrt\beta$-scaled spatial face vectors have joint Maxwell law with one-color covariance the exact-curl projection $\Pi$ on four-dimensional lattice faces. Their products are uniformly integrable by the one-face defect theorem and Cauchy–Schwarz. The averaged tails have bounded higher moments by the slab bound, so interpolation also removes them in the guarded histories.

The adjacent-slab difference must use the marked middle density. Vary the middle links as in [the four-leaf identity](four_leaf_electric_clover.md), allowing independent real three-vectors on the three link axes. On each positive link from the root use the corresponding left rotation, and on the positive link ending at the root use the same right rotation. The Lie algebra length is in imaginary quaternion units. Write $D$ for the resulting Haar derivative. The two real quaternion parts at either time placement have first log derivative $\beta$ times the indicated component of the future-minus-past leaf sums; their second log derivative is minus $\beta$ times the sum of the four $q$'s in each plane weighted by the squared rotation length on that axis. The product of the two adjacent temporal kernels is scalar in Fock space. Twice integrating by parts at fixed outer configurations now puts $D^2$ on the middle weight $C_0 A D_0$, with $C_0,D_0$ the constant ordered coherent pin monomials. Exactly,
$$
 D^2(C_0 A D_0)=C_0(D^2 A)D_0 .
$$
No separate projections between a colored generator and its pin are made. Polarization in the rotation vectors gives every desired pair of axis and color slots. The temporal $q$ terms multiply the original coherent mean by one in the limit by the adjacent-step estimate in the rooted proof. In the spatial Hessian the leading terms are the original coherent word times $\beta(DE_s)^2-D^2E_s$ for spatial Wilson energy $E_s$. The two other terms contain a relative first or second Fock derivative between the same two pin polynomials. Conjugating each fixed pin row through $F^{\pm1/2}$ is uniformly bounded, as are the first and second relative Fock derivatives. The force cross terms therefore cost $O(\beta^{-1/2})$ by the averaged spatial moment bound and the second derivatives cost $O(\beta^{-1})$ in the guarded readings. The dominant spatial terms factor from the free two-row mean by the same spatial CAR argument. In particular the bounded Hessian tends to its flat value even for two different axes: each incident face and finite transport is a bounded fixed word in a rooted spatial patch, whose links tend there to identity in probability. This also gives convergence of its translated mean in every fixed $L^p$.

For the scalar computation after this factorization, let $a$ assign the specified three-color variation to the two consecutive positive spatial links on each tested axis at the middle time. Write $h,e$ for the spatial and temporal parts of its four-dimensional curl. The neighboring temporal $q$ terms contribute $\|e\|^2$, the flat spatial Hessian contributes $-\|h\|^2$, and the scaled spatial force square contributes $h^T\Pi h$ (sum over the color slots). Since $e+h$ is exact, the result is $e^T\Pi e$ for the difference square. Twice the sum of both same-slab squares minus this difference square gives the complete clover square, including the mixed terms between temporal slabs. At distinct axes the Maxwell cross covariance of full clovers vanishes by reflection of a spatial coordinate appearing in only one plane: the four summands at a fixed root represent an equally oriented clover and reflection changes the sign of precisely that plane. This argument uses the reflection of the computed Maxwell covariance *after* the mixed source factorization. Within one plane that calculation gives $\beta\langle F_p^a F_p^b\rangle\to\delta^{ab} C_4/12$, in the normalization $F_{\mu\nu}=(1/8)\sum_p(U_p-U_p^{-1})$. The three spatial planes give the same conclusion by the spatial covariance and coordinate permutation.

For either electric–electric or magnetic–magnetic plane pairs the contracted four-spinor reading is therefore
$$
 \lim\beta\left\langle
    (\Gamma_p F_p^a\lambda^a)(\Gamma_q F_q^b\lambda^b)^T C
             \right\rangle_m
   =\delta_{pq}\,\frac{C_4}{4}\,
             \Gamma_p\,s(m_*)I_4\,C^{-1}\Gamma_q^T C .
$$
The repeated color labels denote the prescribed adjoint color contraction at each physical mark. Since $C^{-1}\Gamma_p^T C=-\Gamma_p$ and $\Gamma_p^2=-I_4$, summing the three planes proves (1). Every subsequence has a further convergent mass subsequence, and $s$ is continuous by the bound below. This gives the stated uniformity.

## A uniform nonzero coefficient and its scope

At zero mass, put $y_\mu=1-\cos k_\mu$. The inverse-symbol denominator equals $2W+W^2-\sum_{\mu\;\mathrm{axes}}y_\mu^2\le2W+3W^2/4$. Jensen, with $\int W=4$ in probability Brillouin measure, gives $s(0)\ge1/5$. At general cap mass the same denominator is $m^2+2(1+m)W+2\sum_{\mu<\nu}y_\mu y_\nu\ge4(1-1/2592)|k|^2/\pi^2$ on the centered cube. The absolute mass derivative of the scalar integrand is at most the reciprocal denominator. The cube lies in the four-ball of radius $2\pi$ and its integral of $|k|^{-2}$ in the same normalization is at most $1/4$. Consequently $|s'(m)|\le\pi^2/[16(1-1/2592)]<1$ and
$$
 s(m)\ge \tfrac15-\tfrac1{2592},\qquad
 \frac{3 C_4}{4}s(m)\ge
 \frac{3\cdot4107931}{4\cdot10^6}\left(\tfrac15-\tfrac1{2592}\right)>0 .
$$
The estimate concerns the two diagonal coincident products, including their physical color and spin contractions. The original B08 numerator involves distinct clocks at $t=N/3$, its electric–magnetic mixed readings with the complete probe, and centered differences of independently integrated columns. Equation (1) supplies a local nonzero normalization in each diagonal sector. The signed lower endpoint of that separated determinant and the admissible quotient remain open.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/82252e4ca0b72faec00a2c8690ece03b9988bc39
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/separated_point_split_ward_mass.md
[old]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/joint_microscopic_gluino_curvature.md
