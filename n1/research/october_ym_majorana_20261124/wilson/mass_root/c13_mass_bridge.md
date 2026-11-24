# The thermal root and all six first-block Clifford mass coefficients

Use the [complete one-step signed mass root](one_step_mass.md) and the actual compact 68-channel extraction with its fixed shortest-path/seam prescription. Let $v_\Gamma$ denote the six coefficients of the **log density** multiplying $\chi^TC\Gamma\chi/2$, for the identity Clifford product or an ordered product of three or four distinct Euclidean gamma matrices. The action in the thermal scalar condition uses the opposite sign. Its positive spatial exponent $b$ and complete rooted norm bound $\epsilon$ include the full external reference at each specified $g$. We use the extraction bounds only in the quadratic fiber at the identity coarse connection.

Write $L_{\min}$ for the minimum coarse period and $q=\pi/N_t^c$ for the allowed thermal angle. For every one of the six products and every signed $|m|\le1/2592$,
$$
 \left|v_\Gamma+\frac1{12}\operatorname{Tr}_{12}
 [(\Gamma^\dagger\otimes I_3)J_q^\dagger K_m J_q]\right|
 \le \mathcal E_N,qquad
 \mathcal E_N=\epsilon\left[\frac{q^2}{2b^2}+e^{-bL_{\min}/2}\right].    \tag{1}
$$
Indeed the nonwinding path-assigned kernel $M(p)$ agrees on every allowed thermal momentum with the nonwinding part of the actual log-density symbol. For $p=(q,0,0,0)$ its difference from $M(0)+q\partial_{p_0}M(0)$ has norm at most $\epsilon q^2/(2b^2)$ by [covariant extraction, (9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_locality_20261124/extraction/covariant_complete_extraction.md). Every first-derivative tensor has Clifford degree one or two, hence its trace pairing with each of the six tested products is zero. Every winding support has cardinality at least $L_{\min}$; its complete rooted norm at exponent $b/2$ is at most $\epsilon e^{-bL_{\min}/2}$. Selecting its ordered quadratic kernel and normalized unitary Clifford trace costs at most one, by the extraction's ordered factor two at retained radius two. This proves (1) for the actual finite torus. The actual identity trace is real: $D_W^\dagger=\gamma_5D_W\gamma_5$ and $Q$ commutes with $\gamma_5$, so the compressed retained spin-color matrix has the same adjoint relation.

At the **unsubtracted** root of the physical thermal condition the identity trace in (1) vanishes exactly. On the other five products the free symbol at the same $m,q$ has zero trace: in the three-time-cell reduction it has only the two spin projectors $(1\pm\gamma_0)/2$, multiplied by color identity. The operator comparison in (1) of the mass note gives
$$
 |v_I(m_*)|\le\mathcal E_N,\qquad
 |v_\Gamma(m_*)|\le C_1g^2+\mathcal E_N
                      \quad(|\Gamma|=3,4).                         \tag{2}
$$

Fix a cubic physical torus of side $\ell$, fine period $N$ divisible by three, fine spacing $a=\ell/N$, coarse spacing $3a$, and $g^2=K/\log N$, $K>0$. The compact-map budget takes $T=1+\log(1/g)$, with $v\le C T^4$ and $b^{-1}\le CT^8$. Its full scalar bound gives $\epsilon\le C[1+T^4/g^2+|\log g|]$: the energy at each center was bounded by $4410ve^{bv}/g^2$ and the remaining compact Pfaffian and Jacobian factors by constants times $v$. In the explicit singleton scalar, $p_r\ge1/2$, and $1\le K_0\le e^{8/g^2}$ follows from the scalar normalized Haar integral. Thus the displayed upper bound retains its full cost. All constants are independent of $N,m$. In this sequence $L_{\min}=N/3$ and $q=3\pi/N$. There exist constants $C,c>0$ independent of $N$ such that at sufficiently large $N$
$$
 \frac{|v_I(m_*)|}{3a}\le\frac{C}{\ell}\left[
       \frac{T^{20}\log N}{N}
       +N T^4\log N\exp(-cN/T^8)\right]\longrightarrow0 .         \tag{3}
$$
Here $T=1+\tfrac12\log(\log N/K)$. Equation (3) controls the actual first-step scalar mass coefficient in its **physical units** on this refinement. It uses neither an infinite-volume Gibbs state nor a zero temporal mode on an antiperiodic torus.

At fixed large $N$, one can also tune the real part of the extracted identity coefficient itself. Its integration uses the same fixed (mass-independent) supports, collars and cutoffs throughout the compact signed interval. Each elementary function is continuous in $m$ by the uniform lifted inverse gap; its integrated scalar normalization stays positive, and the absolutely convergent cluster and path sums have common summable majorants there. Hence $\operatorname{Re}v_I(m)$ is continuous. Equation (1) and $\partial_m F_g>3/2$ put its real zeros within $2\mathcal E_N/3$ of the thermal root and guarantee at least one whenever this neighborhood is strictly inside the signed interval: evaluate first just outside either endpoint of the neighborhood and then use continuity. Equation (3) shows the distance between these first-step tunings also tends to zero in physical mass units. A uniqueness claim for that separate extracted-coefficient condition would need a bound on the mass derivative of its winding and path remainder.

## A surviving reflection of the physical tree-gauge kernel

The first direction in the actual increasing-coordinate forest admits a reflection even though arbitrary axis permutations need transformed-forest insertions. Number the directions in their existing increasing order and call the first $i$. On the fine covering lattice the reflection sends $n_i$ to $2-n_i$, fixing the other coordinates. A site $3X+r$, $0\le r_\mu\le2$, goes to a site with $X_i\mapsto-X_i$, $r_i\mapsto2-r_i$. In the rooted increasing-coordinate path tree an internal edge in direction $k$ is in the forest precisely when every offset later than $k$ is zero. Reflection of the first offset preserves this test in every direction. It reverses some edge orientations but preserves the complete set of **unrooted** forest links. The reflected root may lie at offset two of its new cell; the straight first-axis tree path back to the new root consists of identity links in exact tree gauge.

Consequently the reflected gauge variables furnish a permutation and inversions of the nonforest links on the same product Haar domain. Reflection preserves the full Wilson plaquette action. In tree gauge both forest connectors in each of the 81 averaged gauge paths are identity, leaving its three straight fine links. Reflection permutes their offsets. In the first orientation it reverses the corresponding coarse edge and the straight triples; taking their inverses conjugate-transposes the quaternion mean. With coarse links equal to identity this preserves both its scalar trace and its exact Haar normalizer. The forest orbit integration decouples for this source-free-in-$\eta$ coefficient. The fermion average $Q$ is the constant cell sum and intertwines the reflection. On the antiperiodic covering spinors reflection preserves the temporal spin character, including when $i$ is time; representing it in a fixed seam frame induces exactly the corresponding cell-constant seam sign. The spin lift $S=\gamma_5\gamma_i$ is unitary, reverses the sign of $\gamma_i$ and fixes all other gamma matrices by conjugation. Conjugation of the Wilson operator by the joint site/spin reflection and the same covariance of $Q$ give the exact reflection identity for $K_m$. Positivity of the lifted scalar Pfaffian fixes its sign under this change by its determinant. This proof uses the physical coarse identity fiber and does not impose its symmetry on an arbitrary gauge/source functional.

For an allowed thermal momentum in the time direction, reflection either preserves $q$ or sends it to $-q$. The traced mass projections are even under the latter change. Indeed $K_m^T C=C K_m$ on the full lattice, hence its symbol satisfies $K_m(-q)^T=C K_m(q)C^{-1}$, where the symbol is the compressed spin-color matrix in (1). Each mass product obeys $\Gamma^T=C\Gamma C^{-1}$ by the actual Majorana transpose signs for degrees zero, three and four, and $\Gamma^\dagger$ is a real sign times $\Gamma$. Transposition and cyclicity give the asserted evenness. It follows for every real $m$ in the signed interval that
$$
 \operatorname{Tr}_{12}
  [(\Gamma^\dagger\otimes I_3)J_q^\dagger K_mJ_q]=0
 \quad\text{whenever $\Gamma$ contains the first forest axis and }
             |\Gamma|\in\{3,4\}.
$$
Thus the three triples containing $i$ and the degree-four channel satisfy $|v_\Gamma|\le\mathcal E_N$ already at any such $m$. At the unsubtracted thermal root, (3) holds for **five** first-block mass coefficients: these four and the scalar. The remaining triple consists of the three axes other than $i$ and still satisfies the weaker estimate in (2). This comparison preserves the given C13 support prescription even if its separately assigned winding activities do not themselves intertwine the reflection.

A common all-scale physical Ward mass and overlap with a specific negative average-sign wedge of prescribed numerical width remain open.
