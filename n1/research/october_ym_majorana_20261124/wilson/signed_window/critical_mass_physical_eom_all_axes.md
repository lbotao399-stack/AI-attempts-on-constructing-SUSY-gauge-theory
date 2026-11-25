# Exact all-axis gauge equations through every finite Wilson blocking depth

On the [original averaged gauge history](../../../stage40_20261124/compact/averaged_compact_coercivity.md) ending at side at least two, the derivative of each retained edge in any of the four directions lifts through its 27 private boundary bonds. The lift and its Haar divergence are integrable at every finite cutoff. Every other transition at the same step and every fermion average are fixed. This gives an undivided equation for the original gauge and two-gluino hopping variations, against arbitrary joint differentiable sources at any depths.

**Crossing derivative under the reference Haar measure.** For a retained edge in direction $\mu$, group its paths by the 27 transverse offsets $r$. At each offset its three paths contain the same private boundary link $B_r$, with positive orientation. Their average is $A_r B_r$, where $A_r$ is a real-linear map on the four-dimensional quaternions, the mean of three isometries given by the corresponding fixed prefix and suffix multiplications. The full mean is $M=27^{-1}\sum_{r\;\mathrm{transverse\ offsets}}A_r B_r$. None of the $B_r$ occurs in a root forest or any other coarse edge's paths. With the Euclidean metric on quaternions and on the tangent spaces of unit quaternions, the crossing derivative $L$ and its smallest output singular value $\sigma$ satisfy
$$
 L(v)=27^{-1}\sum_{r\;\mathrm{transverse\ offsets}}A_r v_r,
 \qquad
 \sigma^2=27^{-2}\min_{|y|=1}
       \sum_{r\;\mathrm{transverse\ offsets}}
       |\operatorname{proj}_{B_r^\perp}A_r^*y|^2 .
 \tag{1}
$$
The definition is invariant under local changes of color frames: the crossing tangent maps and the output change by isometries. In the two cells put the [prescribed forest](../../../stage40_20261124/extraction/forest_symmetry_and_channels.md) to identity. Conditional on the original forest links all other gauge-fixed links are still independent Haar, by bi-invariance. If all offset coordinates later than $\mu$ vanish, the two intra-cell $\mu$ links at that transverse offset on either side are tree links and $A_r$ is the identity. Otherwise all four intra-cell $\mu$ links are outside the tree. Writing their ordered pairs as $u_0,u_1$ and $v_0,v_1$, respectively, direct expansion of the three lengths of prefix gives
$$
             3 A_r B_r=u_0u_1 B_r+u_1 B_r v_0+B_r v_0v_1.
 \tag{2}
$$
The five links of this formula are distinct; the neighboring parent cells are distinct. Different offsets use disjoint sets of these Haar variables.

For fixed unit $y$, condition in (2) on $u_1,v_0,v_1$. The first summand in $3A_r^*y$ is $(u_0u_1)^{-1}y$, Haar on the unit three-sphere; the other two are fixed. The intersection of that sphere with a ball of radius $t<1/4$ about any center has probability at most $Ct^3$: if nonempty, center a chord ball of radius $2t$ at one point of the intersection and integrate its radial area. Hence $\mathbb E |A_r^*y|^{-2}\le C$. Conditional on $A_r$, $B_r$ is still independent Haar. For any fixed nonzero $z$, the same two-cap estimate gives $\mathbb E|\operatorname{proj}_{B_r^\perp} z|^{-2}\le C|z|^{-2}$. The exact tree case has $|A_r^*y|=1$. Thus every group has probability at most $Ct^2$ of projected length at most $t$, uniformly in $y$.

The functions in (1) are individually $1$-Lipschitz in $y$. Cover the unit three-sphere by at most $Ct^{-3}$ points within distance $t$. If $\sigma\le t$, at one such point every projected length is at most $28t$. Independence of the 27 offsets yields
$$
       \Pr_{\rm Haar}(\sigma\le t)\le Ct^{51},\qquad
       \mathbb E_{\rm Haar}\,\sigma^{-s}\le C_s\quad(0<s<51).
 \tag{3}
$$
All constants in (3) are independent of the period and edge. Conditional forest gauge fixing was used only to evaluate these Haar bounds.

**Physical equation.** For the left generator $X$ at the outgoing link $V$, the required derivative of the mean is $XM$. On full-rank fields take the crossing vector
$$
              Y=L^*(LL^*)^{-1}(XM).
 \tag{4}
$$
Then $YM=XM$. With $X_VV=XV$, the normalized kernel obeys $(X_V+Y)k(V;M)=0$ exactly by its simultaneous left-rotation invariance. The lift uses only private boundary links. Its norm is at most $|X|/\sigma$. Smoothly regularize by replacing $LL^*$ in the inverse by $LL^*+\tau I$, $\tau>0$. The maps $L$ and their first link derivatives are bounded for this fixed stencil (equivalently use fixed invariant frames for the tangent spaces). Differentiating the regularized inverse on the full-rank set bounds the one-layer Haar divergence by $C|X|(1+\sigma^{-4})$ uniformly in $\tau$, with $X$ fixed from the higher layers. This bounds the physical link derivatives of (4) as well. The residual in the mean is $\tau(LL^*+\tau I)^{-1}XM$ and vanishes almost everywhere.

Starting at level $j$, apply (4) successively to each incoming derivative as a left Lie-algebra generator at its own link. Let $Y_i$ be the sum of these variations at level $i$ and $Y_j$ the original terminal derivative. For a given descendant its norm is bounded by a product of at most one $\sigma^{-1}$ per ancestor level. Differentiating its own link for the divergence leaves all higher-level coefficients fixed and costs at most $C(1+\sigma^{-4})$ on that last level. The underlying reference Haar measures on distinct levels are independent; (3) makes each such product integrable at arbitrary finite $j$. Distinct descendant sets and even overlapping fixed stencils cause no extra inverse moment at a given level on each branch. A finite sum over branches suffices.

The original finite-cutoff joint Haar density of every fixed Berezin coefficient is bounded in absolute value on the full compact domain. This includes the gauge and hopping variations of the microscopic density $w$, with their generator coefficients taken out, and all first derivatives of the normalized gauge kernels. Use the smooth regularizations at every level for Haar integration by parts, then dominated convergence by the preceding product bounds. All spinor averages are independent of the private boundary links at their input level. In the notation $K,dH,Z$ of the [last-axis equation](critical_mass_physical_eom_last_axis.md), the resulting identity is
$$
 \frac1Z\int (Y_0w)\Phi K\,dH
 +\left\langle\sum_{i=0}^{j}(\operatorname{div}Y_i)\Phi\right\rangle
        =-\left\langle\sum_{i=0}^{j}Y_i\Phi\right\rangle .
 \tag{5}
$$
All derivatives at other gauge edges vanish unless those edges themselves acquired a lifted generator, in which case adjacent levels cancel on that kernel. Equation (5) allows bounded smooth joint coefficients, including all coincident Majorana rows and all original Pfaffian zeros. The same argument sums any finite list of terminal directions. For terminal-only tests, the two force terms together act by the terminal derivative alone. Thus their combination has the [strict-pole canonical bound](critical_mass_canonical_pinned_radius.md) on each differentiated terminal test, uniformly in the number of steps, as in the last-axis theorem. Estimate (3) is for reference Haar; a cutoff-uniform absolute bound on the two individual physical force terms does not follow from it.
