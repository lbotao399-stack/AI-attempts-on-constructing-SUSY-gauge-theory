# Moving discontinuous staircase events in the compact first-block logarithm

Human operator Li Botao. Derivation by OpenAI Codex, 24 November 2026. Use the first averaged Wilson–Majorana block, the parameters and complete source algebra of [the hard-collar bound](hard_marked_collar.md). The same Gaussian threshold and connected-span bounds hold for chord events measured about the **moving** coarse staircase. The radius of each coarse Pauli coordinate is reduced uniformly as specified below. The original canonical gluino sources and all retained generators are included.

## Haar coordinates for the moving event

Fix a real coarse center $V_0$. In tree gauge keep all 80 orbit matrices per fine cell and write each of its 244 nonforest links as $U_e=E_e(V)W_e$. Here the [staircase](../../stage35_followup_20261124/compact/staircase_reconstruction.md) is the identity on internal links and the corresponding positive coarse link on a boundary-crossing link. For **every real** $V$, the product of fine Haar measures in these coordinates is the same product of $dW_e$ and orbit Haar measures. Its chord events are

$$
 \sum_{e\in x}\|1-E_e(V)^{-1}U_e\|^2
 =\sum_{e\in x}\|1-W_e\|^2\ge g^2 R_x^2 .
$$

The equality is pointwise, including on the boundary of this measurable set. Apply the frozen finite whitening change at $V_0$ only to $W$. Thus $W_e=\exp(i g(T_N(V_0)\phi)_e\cdot\sigma/2)$, with the original fixed principal-domain indicators and exact Haar Jacobians. As $V$ varies, the marked functions and all hard integration domains are now fixed; the physical fine links in the Wilson action, normalized gauge kernels and Majorana density vary. Keep their full change in the integrand.

Use the right chart $V=V_0\exp(i z\cdot\sigma/2)$ with radius $\rho$ in each Pauli coordinate, and put $h=3\rho/2$. Each changed fine link equals its original real value multiplied on the left by $V_0\exp(i z\cdot\sigma/2)V_0^{-1}$ in tree gauge. Lifting the tree gauge back adds a real endpoint conjugation. Inverses carry the opposite exponent in reverse order. An ordered word of at most $d$ varied factors has nonconstant coefficient norm at most $e^{dh}-1$, since all its intervening real factors are unitary. This holds for every real integration coordinate, including outside a principal indicator. It continues the density; no complex coarse argument is inserted into a hard indicator.

## Complete analytic change of the compact density

For the Wilson action $\beta\sum_p(1-\operatorname{tr}U_p/2)$, the log weight change at one plaquette has complete Taylor norm at most $\beta(e^{4h}-1)$. For one normalized gauge kernel put $t=4\kappa/g^2$ ($\kappa=1$ in the source parameter choice) and let $M(z)$ be the average of its 81 transports at the changed fine links. Each transport has at most nineteen factors. Its scalar coarse numerator contains at most twenty including the inverse coarse probe. Denote the exact Haar denominator by $D(M)=\int \exp[t\operatorname{tr}(Y^{-1}M)/2]dY$. Then

$$
 \frac{D(M(z))}{D(M(0))}
 =\mathbb E_{Y\mid M(0)}
 \exp\!\left[\frac t2\operatorname{tr}\{Y^{-1}(M(z)-M(0))\}\right],
$$

where $Y$ has the positive normalized single-edge kernel at the actual real path average. This holds even at $M(0)=0$. The norm of this ratio minus one is at most $\exp[t(e^{19h}-1)]-1$. If $t(e^{19h}-1)<\log2$, the full kernel log difference is bounded by

$$
 t(e^{20h}-1)-\log\!\left(2-\exp[t(e^{19h}-1)]\right).             \tag{1}
$$

This retains the change of the normalization caused by the moving fine links.

For the Majorana factor use the [complete compact logarithm atoms](../../stage40_followup_20261124/compact/global_compact_inverse_logarithm.md) and the [complete scalar and source norm, (1)–(4)](../../stage40_followup_20261124/compact/global_compact_sources_and_surgery.md). Let $J$ bound those atoms in their fine-rooted norm at the available positive fine-link radius $s$, retained radius two and the inherited original radii. Their joint action includes the Pfaffian, the retained quadratic, the original–retained term and the original contact. The variations of a fine link are Pauli coordinates conjugated by real unitaries, hence each rotated coordinate has absolute coefficient norm at most $3\rho$. A coarse coordinate may occur on several fine edges; substitution in an absolutely summable power series still bounds the grouped coefficient norm by its original absolute majorant. Subtracting the value at $z=0$ leaves only terms of positive coarse degree. Therefore at $3\rho\le s$ the sum of the fine-rooted norms of the atom differences is at most $(3\rho/s)J$. This applies also to any additional source rows with the same compact analytic rooted bound. The fixed orbit rotations on canonical original sources are retained exactly.

Each changed boundary-crossing link uses its own coarse edge. After the frozen finite-range change the support of a fine atom on $Y$ is contained in the same enlarged finite neighborhood of its fine cells and endpoints as in the [staircase support proof, (8)–(10)](../../stage40_locality_20261124/background/zero_centered_compact_support.md). Use $v_N$ there, enlarged before the parameter choice if needed to include both coarse endpoints. The transformed cardinality is at most $v_N|Y|$, a transformed root is charged to at most $81v_N$ fine roots and $3bv_N\le a$ for the original fine support exponent $a$. The transformed rooted Majorana difference sum is thus at most $81v_N(3\rho/s)J$.

A fine site is on at most 24 plaquettes, each having at most four sites. The averaging path count in the [kernel response, (3)–(6)](../../stage40_followup_20261124/extraction/original_variable_coarse_response.md) is at most eight kernel supports per fine root and at most 162 fine sites per support, including the coarse edge endpoints. Thus a sufficient upper bound on the total transformed rooted log differences at exponent $3b$ is

$$
 1944v_N e^{12bv_N}\beta(e^{4h}-1)
 +648v_N e^{486bv_N}
  \left[t(e^{20h}-1)-\log\!\left(2-\exp[t(e^{19h}-1)]\right)\right]
 +81v_N(3\rho/s)J.                                                \tag{2}
$$

Choose $\rho>0$ so that (2) is at most $\min\{1/2,b/16\}$ and the preceding two radius conditions hold. Such a choice exists for every allowed $g>0$, independently of the volume, because (2) vanishes continuously with $\rho$. Exponentiating each difference atom gives a globally bounded weak factor minus one of norm at most twice its log norm. Hence the complete change of the density costs at most $b/8$ in the elementary rooted sum. It replaces the fixed-fine-field kernel-only response of the hard-collar proof.

## The connected estimates

At real $z$ the representation is the original compact physical integral with the actual moving events by the Haar identity above. Absolute convergence of the marked connected expansion in the chosen chart supplies its holomorphic continuation at fixed volume. The positive real-base normalization and the external retained Gaussian cancel in all nonempty mixed mark coefficients. Inserting (2) into the hard-collar proof gives its full single-cell bound $3b/8$ at mark radii $e^{\lambda R_x^2}-1$ and its disjoint-set bound $b/2$ with the same Gaussian and span exponents. The single-cell mark $f_x$ may be any bounded measurable function of its local relative links $W_e$ and the retained real orbit matrices, dominated by its rough event. The multi-cell statement has the same interpretation on its declared supports. In particular the discontinuous indicators themselves are included. An arbitrary independently prescribed dependence of a bounded insertion on the moving links would require its own estimate.

The physical marked cumulants, including their scalar values, agree when continued from overlapping real charts by this exact identity. The connected expansion uses the fixed whitening at each chart center. This does not identify a common analytic continuation of each separately assigned polymer atom or prove stability of the later interacting action.
