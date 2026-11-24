# Connected Gaussian bounds for complete Wilson collars

Wilson–Majorana C12, continuation of the comparison requested in [issue 46](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/46). Human operator Li Botao. Derivation by OpenAI Codex. Scientific input `4afe352b91ec4deee2944fc347680fc0d9c4bc6d`.

Fix a real coarse background in the domain of [finite-range whitening, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4afe352b91ec4deee2944fc347680fc0d9c4bc6d/n1/research/stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md). Its gauge Hessian is \(H=\mathcal S''(v)\). Equations (4), (8) there give \(cI\le H<32I\) and \(\|H^{-1}\|_\eta\le B_T^2\) in the exponentially weighted block row/column norm. Distances refer to the paper's periodic fine-link metric. The normalized centered Gaussian of covariance \(H^{-1}\) has three real color coordinates per nonforest link, hence 732 per full cell.

## Separated collars with their actual second moments

Let \(\Gamma_1,\ldots,\Gamma_n\) be nonempty disjoint finite sets of these links, \(n\ge2\), with pair distances \(d_{ij}=\min_{x\in\Gamma_i,y\in\Gamma_j}d(x,y)\ge L\). Take the integer \(L\ge1\) large enough that

$$
32 B_T^2 e^{-\eta L/2}\le \tfrac14,
\qquad e^{-\eta L/2}\le\tfrac12.
$$

For a collar observable \(F_i\), write \(\|F_i\|_2=(\mathbb E_i\|F_i\|^2)^{1/2}\), with its actual Gaussian marginal on \(\Gamma_i\). The values can lie in the even part of the finite Grassmann algebra including the original source and retained variables, with any submultiplicative complete coefficient norm. Products below are taken in that common commutative even algebra. Write \(N=\sum_i|\Gamma_i|\), and use the cover-ball bound \(b(r)=4(2r+3)^4\) from the source. Then the joint cumulant (coefficient of \(t_1\cdots t_n\) in \(\log\mathbb E\prod_i(1+t_i F_i)\)) satisfies

$$
\begin{split}
\|\kappa(F_1,\ldots,F_n)\|
&\le \left[(4/3)^{1/2}3^{1/4}\right]^{3N}
\exp\!\left[N\sum_{r\ge L} b(r)e^{-\eta r/2}\right]
\prod_i\|F_i\|_2
\sum_{T\ \mathrm{spanning\ tree}}\prod_{ij\in T}e^{-\eta d_{ij}/2}.
\end{split} \tag{1}
$$

The constants are independent of volume and of the allowed fixed background. The sum over trees is labeled. An observable bounded by \(A_i\mathbf1_{E_i}\) costs \(A_i\mathbb P_i(E_i)^{1/2}\), including hard compact-domain indicators. If an integrand has additional unbounded factors the displayed \(L^2\) norm retains them. The result applies to source polynomials confined to the specified supports, also after expanding in individually supported marked terms. Each expanded covariance or transport attachment must be included in its true gauge-variable support before testing separation.

## Proof

Write \(D\) for the block diagonal part of the marginal covariance on the union, with one block per collar, and \(C_{ij}\) for its cross blocks. Each diagonal block is at least \(I/32\), by compression of \(H^{-1}\). Give the cross block \(C_{ij}\) an independent complex multiplier \(z_{ij}=z_{ji}\), and set \(R_{ij}=e^{\eta d_{ij}/2}\). On \(|z_{ij}|\le R_{ij}\), every cross-link pair \((x,y)\) satisfies

$$
|z_{ij}|\le e^{-\eta L/2} e^{\eta d(x,y)}.
$$

Compression to disjoint link sets and the block Schur bound thus bound the full off-diagonal matrix in operator norm by \(e^{-\eta L/2}B_T^2\). After whitening each marginal with \(D^{-1/2}\), the covariance is \(I+E\), with \(\|E\|\le1/4\). In particular \(\|(I+E)^{-1}-I\|\le1/3\), and its Hermitian real part is at least \(2I/3\).

Relative to the product of standard real Gaussians the complex density is

$$
r_z(u)=\det(I+E)^{-1/2}\exp\{-u^T[(I+E)^{-1}-I]u/2\}.
$$

The determinant branch equals one at the origin. The minimum singular value of \(I+E\) is at least \(3/4\). Squaring the modulus and integrating, in \(3N\) dimensions, gives

$$
\|r_z\|_2\le(4/3)^{3N/2}3^{3N/4},
\qquad
\left\|\mathbb E_0\!\left[r_z\prod_iF_i\right]\right\|
\le(4/3)^{3N/2}3^{3N/4}\prod_i\|F_i\|_2. \tag{2}
$$

Here \(\mathbb E_0\) is the independent product expectation. Real measurability and the displayed second moments suffice. The Gaussian integral depends holomorphically on the multipliers by domination on a slightly enlarged polydisk (the bound \(1/4<1/3\) leaves room). No derivative of a collar observable occurs.

Expand the cumulant by set partitions; each moment of a block uses the Gaussian marginal on its vertices. For a Taylor monomial in the multipliers draw an edge whenever its power is positive. A disconnected graph gives coefficient zero: setting every edge outside the graph to zero factorizes the Gaussian across its components, so the mixed cumulant vanishes identically. For a connected spanning graph the coefficient equals its coefficient in the joint moment, since every proper partition excludes a crossing edge. These identities hold for complex multipliers by the density formula, or by analytic continuation from the real positive covariance neighborhood. Cauchy's coefficient bound applied to the joint moment in (2) therefore applies to every surviving cumulant coefficient without a partition factorial.

At the physical multipliers \(z_{ij}=1\), put \(q_{ij}=1/R_{ij}\). Sum the absolute bounds. A connected graph contains a spanning tree, so the positive-power geometric sum obeys

$$
\sum_{\mathrm{connected\ powers}\ m}\prod_{i<j}q_{ij}^{m_{ij}}
\le\prod_{i<j}(1-q_{ij})^{-1}
\sum_{T\ \mathrm{spanning\ tree}}\prod_{ij\in T}q_{ij}.
$$

Finally \(-\log(1-q_{ij})\le2q_{ij}\). The ordered sum of \(q_{ij}\) is bounded by the sum over ordered cross-collar fine-link pairs of \(e^{-\eta d(x,y)/2}\). Disjointness and the cover-ball bound make this at most \(N\sum_{r\ge L} b(r)e^{-\eta r/2}\). This proves (1).

## Arbitrary separation for disjoint collars

For the same real reference put \(a=1/32\), \(b=1/c\), so \(aI\le H^{-1}\le bI\). Now the sets need only be disjoint. They can be neighboring links. Write \(\mathbb E_{3b/2,i}\) for the independent centered Gaussian of covariance \((3b/2)I\) on collar \(i\). Then

$$
\|\kappa(F_1,\ldots,F_n)\|
\le (2b/a)^{3N/2}\prod_i\mathbb E_{3b/2,i}\|F_i\|\,
\sum_{T\ \mathrm{spanning\ tree}}
\prod_{ij\in T}\frac{4 B_T^2}{a}e^{-\eta d_{ij}}.                 \tag{3}
$$

Here the source constant \(B_T\) bounds \(H^{-1/2}\) and has no dependence on the tree in this sum. Alternatively use the actual marginal of each collar. Set \(p=3b/a\) and \(p'=p/(p-1)\). The prefactor times the product of expectations in (3) can be replaced by

$$
(2b/a)^{3N/2}(p-1)^{3N/(2p')}
\prod_i (\mathbb E_i\|F_i\|^p)^{1/p}.                            \tag{4}
$$

In particular (4) gives \(\mathbb P_i(E_i)^{1/p}\) separately for every bounded hard-event factor at every inter-collar distance.

**Proof.** For a labeled tree \(T\) fix real parameters \(t_e\in[0,1]\) on its edges. Let \(X_{ij}\) be the minimum parameter on the path between \(i,j\) and \(X_{ii}=1\). At level \(u\) retain edges with \(t_e\ge u\). The same-component indicator matrix at that level is a Gram matrix of component labels. Its integral over \(0\le u\le1\) is \(X\), so \(X\) is positive semidefinite. Repeating its labels for every scalar coordinate in each disjoint collar preserves positivity and its unit diagonal. The Schur product of this matrix with the actual covariance on the union, obtained by multiplying each scalar entry by its corresponding entry in \(X\), has bounds

$$
aI\le \Sigma_X\le bI.
$$

Indeed the Schur product preserves positivity of the differences from the two scalar bounds and preserves the identity. This step uses disjointness. Exact repetition of a physical link in distinct replicas of the *initial* covariance could invalidate its lower bound.

Let \(M(z)\) be the joint Gaussian moment with cross multipliers \(z_{ij}\) as in (2). The [Brydges–Kennedy forest formula](https://arxiv.org/abs/hep-th/9409094) for this moment, followed by collecting the connected component containing all vertices, gives the exact identity

$$
\kappa(F_1,\ldots,F_n)=
\sum_{T\ \mathrm{spanning\ tree}}
\int_{[0,1]^{n-1}}
\left(\prod_{e\in T}\partial_{z_e}\right) M(X)
\prod_{e\in T}dt_e.                                               \tag{5}
$$

For a forest, set the cross multipliers between different components to zero. Its differentiated moment factors by components, so the forest expansion of the moment is the set-partition sum of products of its connected tree integrals. Cumulant inversion gives (5). A smooth extension to the whole parameter cube, if used in the forest formula, exists by a cutoff supported in the positive covariance domain and equal to one on a neighborhood of all forest evaluations. The real forest matrices obey the uniform lower bound just proved; the analytic estimate below supplies the moment throughout a neighborhood.

Perturb each tree edge about its actual value \(X_{ij}\) by a complex number of modulus at most \(a e^{\eta d_{ij}}/(4B_T^2)\). Other entries stay at \(X\). Disjointness and the weighted Schur bound give the perturbation \(\Delta\) operator norm at most \(a/4\). Relative to \(\Sigma_X\), the matrix \(E=\Sigma_X^{-1/2}\Delta\Sigma_X^{-1/2}\) has norm at most \(1/4\). Hence the complex covariance has determinant modulus at least \((3a/4)^{3N}\) and its inverse has Hermitian real part at least \((2/3)\Sigma_X^{-1}\ge 2I/(3b)\). Its absolute density is bounded pointwise by \((2b/a)^{3N/2}\) times the *product* Gaussian density of covariance \((3b/2)I\). In the open polydisk the inverse bound is strict; for locally uniform domination use any compact subset of that open disk. Cauchy's bound on smaller radii, followed by their increase to the given radii, costs one inverse radius per tree edge. Substitution in (5) proves (3) without any derivative of a hard cutoff. Since strict spectral slack is available near the real forest values, the differentiability needed in (5) follows even when only the enlarged Gaussian first moment is assumed.

For (4), the actual marginal covariance \(D_i\) has eigenvalues in \([a,b]\). Relative to its real Gaussian the density of the enlarged covariance \(BI\), \(B=3b/2\), is

$$
\det(D_i/B)^{1/2}
\exp\{u^T(I-D_i/B)u/2\}
$$

in whitened coordinates \(u\). Its \(L^{p'}\) norm is at most \((p-1)^{3|\Gamma_i|/(2p')}\), since \(D_i/B\le I\) and \(I-p'(I-D_i/B)\ge I/(p-1)\). Hölder's inequality gives (4). For a full side-three-cell collar the dimension appearing in both estimates is exactly 732 times its number of cells.

For example, take a centered Gaussian pair of unit variances and correlation \(\rho\), and the two hard half-line indicators. Rotation invariance of an independent standard two-dimensional Gaussian gives the positive wedge angle \(\pi/2+\arcsin\rho\). The connected moment is exactly \(\arcsin(\rho)/(2\pi)\). The accompanying rational Wick calculation also checks connected coefficient selection with unequal covariance edges, repeated powers and marked polynomial inputs.

This bound is for the first-step Gaussian at fixed real background. Nonlinear compact relative-density insertions connecting the collars, their scalar normalization, and analytic response to the actual background remain in C12. Overlapping supports may first be united, but their joint cost must then be estimated on that whole component. The argument gives no new milestone point.
