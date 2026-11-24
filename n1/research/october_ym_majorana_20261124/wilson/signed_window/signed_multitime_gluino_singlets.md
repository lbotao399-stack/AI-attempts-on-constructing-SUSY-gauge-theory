# The fixed-offset multi-time hierarchy of physical gluino singlets at arbitrary vanishing mass

Take the original signed thermal Wilson–Majorana theory at $g_N^2=K_0/\log N$, $K_0>0$, and any real $m_N\to0$, including $m_N=-b g_N^2$. Use a fixed finite set of times with fixed fine-lattice gaps and a fixed finite set of original gluinos on each slice. On each slice carry the color rows along fixed original spatial paths and contract all its colors with invariant tensors, making an individually physical operator. Finite spin and color linear combinations and bounded-degree products of these polynomial insertions are allowed. For every such ordered word the signed normalized original correlation tends to its full free massless infinite Wilson value, with the finite temporal separations unchanged. All fields at the same time use the original joint coherent map, including its coincident Grassmann terms. The result includes microscopic spacetime correlations of gauge-invariant scalar and pseudoscalar mass bilinears at arbitrary vanishing bare mass. It uses neither the sign-window condition nor a static-charge partition bound.

**High spin moments for bounded shifts.** Use $j$ for the spin of a specified bond in the positive electric state, $d=2j+1$, and $\beta=4/g_N^2$. The [component-clipping bound (4)](signed_electric_casimir_tail.md) gives for all integers $J\ge A_0\beta$ and any fixed $M>3$
$$
     \mathbb E(j-J)_+\le C_M\beta\Pr(j>J)+C_M(2+J)^{-M}.
$$
For each fixed integer $p\ge1$ and $a>0$ this implies
$$
    \mathbb E (d/\beta)^p\,1_{d>a\beta}\longrightarrow0 .           \tag{1}
$$
Indeed take $J_0=\lceil A_0\beta\rceil$, $Y=(j-J_0)_+$. Its first moment is $o(1)$ by the [electric first-moment tail](signed_electric_representation_law.md). For real $u\ge0$ the integer bound at $J_0+\lceil u\rceil$ gives $\mathbb E(Y-u-1)_+\le C_M\beta\Pr(Y>u)+C_M(1+J_0+u)^{-M}$. Multiply by $u^{p-2}$ and integrate for integers $p\ge2$ to obtain
$$
 \frac{\mathbb E(Y-1)_+^p}{p(p-1)}
     \le \frac{C_M\beta}{p-1}\mathbb E Y^{p-1}
                    +O_{M,p}(J_0^{p-1-M}),\qquad M>p+2.
$$
This proves $\mathbb E(Y/\beta)^p\to0$ inductively, using $Y\le1+(Y-1)_+$ and the finite-volume factorial tails. Also $d/\beta\to0$ in probability by the established second moment $\mathbb E d^2=O(\beta)$. The bounded interval up to $4(J_0+1)/\beta$ in scaled variables and the remaining $Y$ estimate give (1).

**Transport of a physical bounded insertion across one step.** Let $F$ be the positive full Fock multiplication, $v$ the spatial Wilson gauge multiplier, $A=(vF)^{1/2}$, $K$ the central convolution, and $T=A K A$ the positive physical slice transfer. For a physical Fock/gauge multiplication $O$ put $B=F^{1/2}OF^{-1/2}$. Exact operator multiplication gives
$$
                   TO-(FOF^{-1})T=A[K,B]A.                          \tag{2}
$$
The reversed identity uses $T O$ in place of $O T$ and the inverse conjugation; it also follows by applying (2) to $F^{-1} O F$. For a finite gauge-link polynomial $B$ with bounded canonical coefficients and physical color contractions, the right side has a vanishing insertion effect at a boundary of any fixed temporal cluster of bounded physical insertions. To prove this write its relative electric operator as
$$
       D=K^{-1/2}[K,B]K^{-1/2}.
$$
The identity initially holds on finite electric sums. Each fixed product of finitely many adjoint link entries shifts the spin on each participating bond by one of finitely many values (by Clebsch–Gordan); constant canonical factors commute with link spin projections. With $P_{\boldsymbol j}$ the joint projections on its finitely many bonds, the shift pieces $B_\delta=\sum_{\boldsymbol j}P_{\boldsymbol j+\delta}B P_{\boldsymbol j}$ have norm at most $\|B\|$ by orthogonality of the input and output sectors. They preserve the physical space since each spin projection commutes with gauge averaging. The scalar multiplying $B_\delta P_{\boldsymbol j}$ in $D$ is
$$
 \left[\prod_e\frac{\lambda_{2(j_e+\delta_e)+1}}{\lambda_{2j_e+1}}\right]^{1/2}
 -
 \left[\prod_e\frac{\lambda_{2j_e+1}}{\lambda_{2(j_e+\delta_e)+1}}\right]^{1/2},
$$
where $e$ runs over the finitely many marked bonds and $\lambda_d=2e^{-\beta}I_d(\beta)/\beta$ is the electric eigenvalue. Unmarked convolution factors cancel exactly. The [adjacent Bessel inequalities](physical_running_pressure.md) bound each fixed shift ratio and its reciprocal by $C(1+\max_e d_e/\beta)^C$. They also give convergence of both to one whenever $\max_e d_e/\beta\to0$, uniformly there: one adjacent inverse ratio is between one and $\exp(\operatorname{arsinh}((d+3/2)/\beta))$. Terms with inadmissible shifted labels vanish. Thus each input squared scalar tends to zero in electric thermal mean by (1), as does the corresponding output scalar with the reversed shift. Orthogonality within each shift and the finite sum over shifts yield
$$
        \langle D^*D\rangle_{\rm el}+\langle DD^*\rangle_{\rm el}=o(1).      \tag{3}
$$
For example the bound for a fixed shift on its input sectors is its scalar squared times $\|B_\delta\|^2$, irrespective of whether the thermal state commutes with the sector projections. One can first truncate all participating spins; (1) and the finite-volume factorial tail justify removal. The physical polar factor of $K^{1/2}A$ gives $A[K,B]A=T^{1/2}\widetilde D T^{1/2}$ with (3) in the corresponding slice representation. Suppose the insertions being merged lie to the right of this boundary and the empty gap on the left has length at least $N/2$, including the half step of the polar factor. In the normalized trace use
$$
 \|T^{N/2}\widetilde D\|_{S_2}^2
           =\operatorname{Tr}(T^N\widetilde D\widetilde D^*).
$$
Schatten Hölder assigns exponent $N/a$ to each of the remaining empty stretches of length $a$ (their total is $N/2$) and operator norm to the remaining bounded physical multipliers. The resulting normalized error is $o(1)$ times the product of their norms. The right empty gap uses the adjoint square instead. This argument permits any fixed number of neighboring physical insertions and keeps the original time order.

**Approximating the coherent insertions.** On degree-one canonical rows conjugation by $F$ acts by the bounded positive one-particle matrix $S$ in the [equal-time theorem](signed_slice_gluino_hierarchy.md), uniformly bounded with its inverse. On finite products conjugation acts on their factors. For each fixed real exponent $u$, $S^u$ is uniformly approximable in coefficient-matrix norm by finite gauge-polynomial, finite-range matrices: approximate the spectral function by a polynomial on the common positive interval, and replace the $B_m^{-1}$ occupation block in the finite shear factorization by its polynomial approximation with $B_m$ finite range. All such approximations are gauge covariant. Thus an ordered product of a fixed number of canonical linear rows transformed by fixed powers of $S$, with finite spatial paths for its color contractions, is uniformly approximable by finite gauge-link and canonical polynomials. Moreover an error of row norm $\varepsilon$ is still bounded by $C_u\varepsilon$ after any fixed further power of $S$. A finite product error follows by telescoping, also after these further conjugations. The finitely many global color components of an invariant contraction are summed together. This includes the [original equal-time source map](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md), which uses $S^{-1/2}$ and $S^{1/2}$ on its coherent halves and preserves the indicated order.

For such $O$, first approximate $B$ of (2) in this row-product form by a physical finite polynomial $B'$. The two terms (2) lose at most $C\varepsilon$ in their bounded-spectator thermal traces: the relevant approximating operators are $F^{-1/2}B'F^{1/2}$ and $F^{1/2}B'F^{-1/2}$, both controlled by the same row error. Apply (3) at fixed approximation and then send $\varepsilon\downarrow0$. This avoids estimating an inverse heat factor acting on an arbitrary approximation error.

**Collapsing the temporal cluster.** Given the fixed increasing times, there is an exterior empty thermal gap $N-O(1)$. Move the first insertion **forward** through one following transfer using $O T=T(F^{-1}OF)$ plus the error obtained from (2). This error is now next to the long preceding gap. Repeat until the next insertion, multiply the two operators in the original order, and continue. Only finitely many one-step conjugations and products occur; after each, the preceding gap has grown and all remaining operators are uniformly bounded in the physical space. The collapsed expression contains a single-slice canonical word with the appropriate distinct powers of $S^{-1}$ on the earlier rows. In the free flat model this same algebraic procedure is *exact*, since the color-trivial free kinetic step commutes with the fixed canonical rows, and the free temporal transfer is its spatially constant $F(I)$. Thus the resulting flat canonical polynomial is exactly the free multi-time Wilson word, including the thermal orientation of every odd insertion.

To compare the collapsed word with this value, truncate the finitely many row transformations and paths first. In the actual positive spatial marginal all fixed closed words tend to identity, and all finite open coefficients become flat in the rooted frame. The [equal-time pure canonical theorem](signed_slice_gluino_hierarchy.md) then computes the flat vacuum expectation of the collapsed polynomial. Uniform row approximation removes the truncations. Original gluinos at coincident times were mapped together before moving the different-time operators; no multiplication of separate coherent maps was used to reconstruct a coincident contact. All the intermediate fused words here are physical singlets. This solution does not include intervals carrying unsaturated external color, a curvature divided by $g_N$ in the transported source, or physical time gaps growing with the cutoff.
