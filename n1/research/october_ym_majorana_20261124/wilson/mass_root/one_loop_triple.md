# A nonzero third-grade Clifford coefficient of the ordered forest at one loop

Use the first ordered coordinate as Euclidean time, with spatial directions $1,2,3$. On the isotropic coarse torus $(5,5,5,5)$ and on compatible rectangular tori the actual first-step quadratic at the identity retained gauge connection has a nonzero $g^2$ coefficient in the matrix $\Gamma=\gamma_1\gamma_2\gamma_3$. The result concerns the thermal plane-wave projection of the full logarithmic action. On the coarse torus $(6,3,3,2)$ it also holds after tuning the scalar with the free thermal offset subtracted.

## Fixed-torus limit of the compact average

In the forest gauge write $U_e=\exp(i g\phi_e\cdot\sigma/2)$ with fixed tree links. For real link three-vectors, $d\phi$ denotes their oriented fine plaquette curls, and $B\phi$ the mean of the oriented linearized three-edge straight paths for each coarse edge. All 81 paths occur, each with coefficient $1/81$. The forest connectors are identity only after this gauge choice. For one coarse edge let $M$ be the quaternion mean of its paths, with scalar coordinate $q_M$ and Euclidean norm $t$. At a fixed fluctuation $\phi$, the vector part of $M$ is $g B\phi/2+O(g^2)$. Thus
$$
 4(t-q_M)/g^2=4|\operatorname{Im}M|^2/[g^2(t+q_M)]\longrightarrow |B\phi|^2/2 .
$$
The residual from the actual Haar denominator is
$$
 \log Z(4t/g^2)-\log Z(4/g^2)-4(t-1)/g^2\longrightarrow0.
$$
Indeed $t-1=O(g^2)$ and $(\log Z)'(h)\to1$, since normalized sphere Haar tilted by $e^{h\operatorname{Re}U}$ concentrates on $\operatorname{Re}U=1$. The fine plaquettes similarly give $|d\phi|^2/2$. The exact Haar densities and positive lifted Pfaffian tend pointwise to their values at zero. The full scaled relative stability bound (2) of [the compact marginal theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/integration/curved_compact_marginals.md) gives a Gaussian integrable majorant on the whole fixed finite torus, after dividing the integrand by its zero-field value. The limiting Hessian $H=d^\dagger d+B^\dagger B$ is strictly positive by the same lower bound. All polynomial moments converge to those of three independent real Gaussians with covariance $H^{-1}$ on mutable links. This also holds along any real mass family tending to zero in the signed window. All fixed-volume factors cancel on normalizing the measure.

Write $G_0=(D_W(I,m)+Q^\dagger Q)^{-1}$ and use the thermal embedding $J_q$ of [the scalar root theorem](one_step_mass.md). For a forward link $e=(x,y)$ in direction $\mu$ let $P_\mu^\pm=(I\pm\gamma_\mu)/2$, and let $\sigma_e$ be its fine thermal seam sign. Introduce the color-free first-derivative and tadpole hopping matrices by
$$
 V_e=-\sigma_e|x\rangle P_\mu^-\langle y|
             +\sigma_e|y\rangle P_\mu^+\langle x|,\qquad
 S_e=\sigma_e|x\rangle P_\mu^-\langle y|
             +\sigma_e|y\rangle P_\mu^+\langle x|.
$$
Writing $J(\phi_e)$ for the skew color generator of the adjoint rotation, the fine Wilson difference has linear term $g V_e J(\phi_e)$, and quadratic term $-g^2 S_e J(\phi_e)^2/2$, summed over the mutable links. For the three unit color axes the squared generators sum to $-2I$. Thus the mean quadratic difference divided by $g^2$ tends to $\sum_e(H^{-1})_{ee}S_e$, and the ordered pair of linear vertices in the quadratic resolvent expansion contracts with $-2(H^{-1})_{ef}$. The linear expectation is identically zero at every $g$ by simultaneous color-rotation invariance. The free term is constant in the gauge variables and its expectation equals itself for the full normalized law. Thus coupling derivatives of the vacuum factor, lifted Pfaffian, Haar density and normalized kernels cannot contribute through the constant or linear terms. Their remaining contribution at this order is precisely the limiting covariance derived above. At zero original source the logarithm in retained generators has quadratic coefficient equal to the mean quadratic; connected products of two retained quadratics start at degree four. Norm bounds for derivatives of the real orthogonal hops, the uniform compact lifted inverse, and the fixed-volume Gaussian moments control the remainder after division by $g^2$. In the full normalized quadratic $K_m=3I-3Q\mathbb E GQ^\dagger$, the spin matrix multiplying $g^2$ on the external thermal wave is therefore
$$
 J_q^\dagger QG_0\left[
 3\sum_{e\;{\rm mutable\ links}}(H^{-1})_{ee}S_e+
 6\sum_{e,f\;{\rm mutable\ links}}(H^{-1})_{ef}V_eG_0V_f
 \right]G_0Q^\dagger J_q .                                         \tag{1}
$$
The color block is the identity. The tadpole has zero trace against $\Gamma^\dagger$: the free external factors carry only $I,\gamma_0$, and a single hopping projector contains at most one spatial gamma. The graded coefficient is one quarter of the spin trace against $\Gamma^\dagger$ in (1).

## Exact finite-field certificate

At each gauge coarse momentum $k$, represent a field on sites $3X+r$ by $e^{ikX}$ times an 81-site column. A link with residue $r$ in direction $\mu$ has other endpoint $y$ in cell $X+\delta$, where $\delta=\hat\mu$ for $r_\mu=2$ and zero otherwise. Its vertex between incoming momentum $p$ and outgoing momentum $q$ has the two blocks
$$
 V_e(q,p)_{ry}=-e^{ip\delta}P^-_\mu,\qquad
 V_e(q,p)_{yr}=e^{-iq\delta}P^+_\mu .
$$
The external wave has zero spatial momentum. Take $p=q-k$ for the internal fermion. The gauge inverse on the 244 mutable edges is
$$
 [d(-k)^T d(k)+B(-k)^T B(k)]^{-1}.
$$
On the 324 fine spin components use $G_0(p)$, including the full $Q^\dagger Q$ and all images of the fine momenta in the three-site cell. Sum the fibers and divide by the number of coarse cells. All entries belong to the cyclotomic field generated by the Bloch phases and $i$, with rational denominators. Mapping its roots to primitive roots of the same orders in a finite prime field commutes with the complete momentum sums; the spin trace is independent of the representation of $i$. Every inversion in each successful replay has a nonzero modular pivot after row exchanges. A nonzero residue proves nonvanishing over the original cyclotomic field.

At $m=0$, the coefficient of $\gamma_1\gamma_2\gamma_3$ from (1) has these exact residues.

| Coarse periods (time first) | Prime | Residue |
|---|---:|---:|
| $(2,3,3,2)$ | 97 | 15 |
| $(2,3,3,2)$ | 193 | 149 |
| $(6,3,3,2)$ | 193 | 120 |
| $(2,5,5,5)$ | 401 | 60 |
| $(5,5,5,5)$ | 401 | 32 |

The fully isotropic box excludes any exact symmetry that would remove this thermal coefficient on all compatible cubic tori. In the $(6,3,3,2)$ box the free-offset-calibrated scalar root has $|m|\le 2C_1g^2/3$, and the free triple vanishes identically at every $m$. The same fixed-volume dominated limit proves a nonzero leading $g^2$ coefficient at this tuned root. Its dimensionless value tends to zero as $g\to0$.

The [standalone finite-field replay](verify_one_loop_triple.py) requires Python and NumPy. Its default command is `python3 -I -B verify_one_loop_triple.py`. It asserts the rectangular residue and all four reflection-forbidden zeros. Use `--coarse 5 5 5 5 --prime 401` for the isotropic certificate, `--coarse 6 3 3 2 --prime 193` for the calibrated case, and `--prime 97` to run the default box at the second prime. The optional `--check-pairs` independently contracts all ordered edge pairs after taking their spin traces, and compares the result in each fiber with the matrix contraction that multiplies the edge covariance first. The default and isotropic boxes take 36 and 625 fibers, respectively; each fiber inverts matrices of sizes 244 and 324. Add `--resources` for elapsed time and maximum resident memory. A fixed-box nonzero thermal projection does not determine the zero-momentum extracted counterterm in isotropic refinement. The interacting unsubtracted root has a nonzero free thermal mass shift at fixed periods and is distinct from the calibrated root used here.
