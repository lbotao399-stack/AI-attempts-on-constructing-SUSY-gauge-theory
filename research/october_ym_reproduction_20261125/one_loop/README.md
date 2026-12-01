# The October one-loop coefficient on a shrinking momentum shell

**Pure Yang–Mills recovery, Issue #112.** We rebuilt all seven unmodified modules in `YM/Next/STATIONARY/OneLoop/` at committee commit `b379615f559643d30b49fb2e05e1efb83d755fc8`. Their source and compiled dependencies use Lean 4.32.0. Sixteen project modules and the isolated SU(2) Lie algebra check import the pinned code. Their 64 audited theorem axiom reports list `propext`, `Classical.choice` and `Quot.sound`. [Shell bounds and pole](OctoberShell.lean) · [Actual pure lattice integral](OctoberPhysicalShell.lean) · [Replay receipt](replay.json) · [Independent integral check](shell_review.md) · [Pure construction dependency audit](supplier_review.md)

Removing the one-loop infrared regulator on a common bare record gives a continuously differentiable Hessian on the real momentum torus. For the transverse equal-color component, the coefficient of $t^2\log(1/|t|)$ is $-11/(3\pi^2)$ in the October metric. Its nonzero value forces the absolute sum of any finite-regulator two-curl kernel to grow at least logarithmically with $L$. [Massless limit and curvature sum rule](massless_hessian_response.md) · [Independent analytic review](massless_limit_review.md)

At equal block and torus sides, the zero and first transverse determinant Hessians recover the October $SU(2)$ logarithmic slope. At side $n\ge\max(2,L)$ their coefficient error is at most $C(L/n)^2$. The proof uses an analytic neighborhood whose radius grows with real loop momentum, so the fourth derivatives cost only an integrable sixth inverse power at fixed cutoff. The physical curvature kernel has decay width $c/(65536L)$ in fine lattice units and a weighted sum bounded by $C L^{24}$. The uniform rates are proved analytically. Lean checks the physical strip, inverse weight, exact lift width, and vertex and trace identities. [Equal-side proof](uniform_hessian_locality.md) · [Independent finite-period review](diagonal_period_review.md) · [Formal Wilson theorem](OctoberHessianWard.lean)

The physical ghost determinant Hessian is jointly holomorphic on a complex polydisc of radius $d h(q)$ about each real internal momentum $q$ in the Brillouin cube and each real external momentum of norm at most $K/L$. Here $h(q)^2=L^{-2}+\mathrm{shadeK}(q)^2$. Its absolute value is at most $C/h(q)^2$ and its fourth directional derivative at the center is bounded by $24C/(d^{4}h(q)^6)$ after shrinking $d$. The two physical propagators have the corresponding all-order derivative bounds. [Calculation and verification scope](centered_ghost_hessian.md) · [Formal ghost Hessian](OctoberMarkedRegulator.lean)

## The pure coefficient and its error on one shell

In the source's four-dimensional Cartesian momentum measure $d^4k/(2\pi)^4$, let $r=|k|$, with external momentum along axis 0 and transverse polarization in axis 1. For the adjoint Casimir $C_A$ in the October color metric, the continuum pole of the pure gauge and ghost Hessian is
$$
 4C_A\left(\frac{k_1^2}{r^6}-\frac{4k_0^2 k_1^2}{r^8}-\frac1{r^4}\right).
$$
On the unit sphere put $n=k/r$. Permutation symmetry and $|n|^2=1$ give $\mathbb E n_0^2=1/4$. Rotation through $\pi/4$ in the 01 plane gives
$$
 \mathbb E n_0^4=\tfrac14\mathbb E(n_0+n_1)^4
                =\tfrac12\mathbb E n_0^4+\tfrac32\mathbb E(n_0^2n_1^2).
$$
Squaring $|n|^2=1$ now gives $1=(4\cdot3+12)\mathbb E(n_0^2n_1^2)$. Since the area of the unit three-sphere is $2\pi^2$, the integrated pole between radii $0<a\le b\le1$ is exactly
$$
 \frac{4C_A}{8\pi^2}\left(\frac14-\frac4{24}-1\right)\log\frac ba
 =-\frac{11C_A}{24\pi^2}\log\frac ba .
$$
The October source implements these steps as `joy_two`, `joy_heights`, `polar_m`, and `poleSpin`. Its theorem `astronomy` bounds the difference between the original pure lattice one-loop amplitude and this pole by $D/r^3+D\mu^2/r^6$ above the infrared parameter $\mu$. The constant is uniform over all records satisfying the particular fixed hypotheses of `astronomy`. The proof uses the original stationary gauge and ghost vertices. Its call by `Stationary.pouring` feeds the actual selected pure history through `ThroughLaunch.sailsW`. [Original pole and whole-domain estimate](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L326) · [Original uniform supplier](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L276)

Keeping both radii when integrating the error gives the upper bound
$$
 \frac{D}{8\pi^2}
 \left[b-a+\frac{\mu^2}{2}(a^{-2}-b^{-2})\right],
 \qquad 0<\mu\le a\le b\le1 .
$$
Take $\mu=t^3$, $a=t^2$, $b=2t^2\le1$. The exact radial cost in square brackets is $t^2+3t^2/8$. Hence the integral of the pure lattice one-loop amplitude over that shell differs from $-11 C_A\log(2)/(24\pi^2)$ by at most $11Dt^2/(64\pi^2)$. The logarithmic width stays fixed while the absolute error vanishes. The Lean theorem `pure_records` obtains its constant directly from October's `astronomy` for its own amplitude `keelRay (amena …) …`. The final theorem `pure_record_integrals` uses `HouseWord.done` on the same record and proves Bochner integrability before subtracting the two integrals. The covered values of $t$ are those for which the record has infrared parameter $t^3$. On $|k|=t^2$, `sphere_error` also bounds the absolute difference of the actual and homogeneous integrands, multiplied by $|k|^4$, by $2Dt^2$ in every direction.

### The full Brillouin-zone remainder

The same records give the source's global bound $|F(k)|\le A/(r+\mu)^4$ and the shell error constant $D$ above. Here $F$ denotes the original pure transverse amplitude. For $0<\mu\le1$, the unit ball is inside the source cube, and the cube is inside the ball of radius $2\pi$. The three absolute radial costs are
$$
 \int_0^\mu\frac{r^3}{(r+\mu)^4}\,dr=\log2-\frac23,\qquad
 \int_\mu^1\left(1+\frac{\mu^2}{r^3}\right)dr
 =1-\mu+\frac{1-\mu^2}{2},\qquad
 \int_1^{2\pi}\frac{dr}{r}=\log(2\pi).
$$
For the first identity set $v=1+r/\mu$ and integrate $1/v-3/v^2+3/v^3-1/v^4$ from 1 to 2. For the third use $r^3/(r+\mu)^4\le 1/r$ outside the unit ball. Therefore the same real coefficient $\alpha$ called `alphaPay` in the source, under its analytic hypotheses, obeys the explicit whole-zone estimate
$$
 \left|\alpha+\frac{11C_A}{24\pi^2}\log(1/\mu)\right|
 \le \frac{A}{8\pi^2}\left(\log(4\pi)-\frac23\right)
    +\frac{D}{8\pi^2}\left(1-\mu+\frac{1-\mu^2}{2}\right).
$$
This proof refines the integration of `Waves1` outside the middle shell. The constants $A,D$ still come from the original gauge and ghost estimates. The radial identities are also checked symbolically. [Cube and source Fourier measure](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L23) · [Original full-zone proof](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L346)

## Recovery from finite-torus Hessians

For each block side $L$, the October determinant has a common analytic symbol on its admissible sequence of finite tori. The theorem `common_hessian_supplier` exposes the symbol, its strip and its log bound in one statement. The theorem `pole_test_alias` identifies the axial discrete Fourier coefficients of the physical Hessian. Weighting them by the squared centered frequency recovers the pure $SU(2)$ coefficient. For $L>1$, once the finite-period error is at most one, the signed estimate divided by $\log L$ differs from $-11/(3\pi^2)$ by at most $(D+1)/\log L$. At each period the zero and first axial samples alone also recover the coefficient, with the finite-period error calculated in the proof. A single path record matching all Wilson action derivatives through degree four works at every torus side. Lean verifies the diagonal limit for arbitrary colors and every period schedule eventually above its threshold. The determinant proof covers both block-side parities. [Wilson starting-action limit](OctoberHessianLimit.lean) · [Independent scope review](hessian_limit_review.md) · [Finite estimator, error and ordered limit](finite_hessian_recovery.md) · [Lean proofs](OctoberHessianGrid.lean) · [Separate analytical review](finite_grid_review.md)

The internally averaged determinant is uniquely recoverable for every real external momentum and every ordered pair of link and color labels. A four-dimensional discrete Fourier transform of one complete torus grid gives an exponentially convergent interpolation, including derivatives at fixed block side. An internal odd Fourier character difference shows exactly which integrand information the measurements can lose. [Reconstruction and estimates](mixed_hessian_recovery.md) · [Formal uniqueness and counterexample](OctoberHessianResponse.lean) · [Independent derivation check](hessian_response_review.md)

The closed $SU(2)$ Wilson theorem produces one starting record before the block side is chosen. The measured tensor satisfies both lattice gauge Ward identities and factors through a local plaquette kernel on both legs. The same tensor gives the signed slope $-11/(3\pi^2)$. [Curvature derivation](wilson_curvature_response.md) · [Closed theorem](OctoberHessianWard.lean) · [Independent scope review](hessian_ward_review.md) · [Color normalization](su2_slope_review.md)

## One free Wilson–Majorana loop in the same momentum routing

For one adjoint Majorana field, the free Wilson link vertices and the Pfaffian factor $1/2$ give the following homogeneous term. Here $[u^2]$ extracts the quadratic Taylor coefficient in the external momentum $u e_0$.
$$
 [u^2]\;\frac{2C_A(2k_1^2-r^2-u k_0)}
                   {r^2(r^2+2u k_0+u^2)}
 =2 C_A\left(\frac1{r^4}
 -\frac{2(k_1^2+k_0^2)}{r^6}
 +\frac{8k_0^2 k_1^2}{r^8}\right).
$$
The reference calculation derives this expression from the full two-link spin trace and checks that the same-link term has zero coefficient in this routing. The $k_1^2$ and $k_0^2k_1^2$ terms cancel against October's pure pole, at each nonzero momentum. The resulting integrand is
$$
 -2 C_A\left(\frac1{r^4}+\frac{2k_0^2}{r^6}\right).
$$
Its shell integral is $-3 C_A\log(b/a)/(8\pi^2)$. In October's $SU(2)$ unit color direction $C_A=8$. The pure, Majorana and summed integrals per unit logarithmic width are $-11/(3\pi^2)$, $+2/(3\pi^2)$ and $-3/\pi^2$, respectively. The sign is that of the source's integrated Hessian. The bare Wilson parameter multiplies $\sum_{p\,\mathrm{plaquettes}}(1-\operatorname{ReTr}U_p/2)$ as $4/g^2$. [Wilson trace, representation normalization and remainder proof](majorana_reference.md) · [Exact spin and Taylor check](check_wilson_trace.py)

In the massless free Wilson lattice loop the difference from its homogeneous pole is bounded by $C/r^2$ at sufficiently small $r$, uniformly in direction. On the preceding shell the integrated absolute remainder is at most
$$
 \frac{C}{8\pi^2}\int_{t^2}^{2t^2} r\,dr=\frac{3C}{16\pi^2}t^4 .
$$
Thus the **October pure one-loop lattice amplitude plus the massless free Wilson–Majorana lattice loop** differs from $-3C_A\log(2)/(8\pi^2)$ by at most $11Dt^2/(64\pi^2)+3Ct^4/(16\pi^2)$. The fermion estimate is proved in the signed calculation linked above. The Lean file proves the pure shell estimate, the pointwise homogeneous cancellation, and the integral of the combined homogeneous pole. To use this calculation in the interacting SUSY construction requires the fermionic estimate for the **blocked** Majorana operator and its coupling to the October gauge fluctuations, uniformly on the selected history.

## Replay

With the package compiled at the pinned revision and SymPy installed in the Python interpreter, run the following from this packet. The two arguments name the committee package directory and the Lean 4.32.0 executable directory.

```sh
python3 -I -B replay.py "$package" "$toolchain_bin"
```

The script verifies the official source manifest, the nine dependency revisions, and the compiler version. It compiles the seven upstream files into private scratch in dependency order, puts the fresh objects on the import path, checks the complete named set of project theorem axiom reports, and reruns the symbolic spin trace and exact finite-grid transforms. For the SU(2) example, the runner extracts the pinned Lie algebra and its simplicity proof into an isolated namespace, exposes thirteen private names and omits the downstream existence endpoint. The receipt records both source hashes. Other compiled dependencies come from the existing pinned build. The original sources and their build objects stay in place. [Isolated replay](replay.py)

The full submission, controls, acceptance and OPE Comparator replay belongs to the project-wide [reproduction record](../README.md).
