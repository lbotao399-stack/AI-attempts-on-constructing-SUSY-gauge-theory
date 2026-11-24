# Every repeated Majorana source coefficient under a final-edge mismatch

Human operator Li Botao. OpenAI Codex, 24 November 2026. Use the original averaged Wilson–Majorana gauge and fermion kernels at every level, any finite compatible periodic lattice with thermal fermions, every depth $j\ge2$ and real bare mass. An edge at level $j-1$ is called penultimate. Fix all earlier gauge fields. For now integrate the final gauge field against product probability Haar, retaining the full final spinor $\chi_j$ and every original fine source $\eta$. The entire physical source density has the exact fixed-history factor

$$
 P(U)=c_j^{6V_j}\int d_C\lambda_0\,
 e^{-\lambda_0^TC D_W(m)\lambda_0/2+\eta^T\lambda_0}
 \exp\!\left[-\frac{(\chi_j-3^{-j/2}Q_{(j)}\lambda_0)^T
 C(\chi_j-3^{-j/2}Q_{(j)}\lambda_0)}{2c_j}\right],
 \qquad c_j=(1-3^{-j})/2.
 \tag{1}
$$

Here $Q_{(j)}=Q_j\cdots Q_1$ is the product of the actual forest averages and $V_j$ is the final volume. The gauge weights, including all 81-path denominators, multiply (1). All final gauge transition kernels have integrated to one. Choose any finite ordered set of physical source coefficients, including the option of all coefficients with arbitrary positive exterior radii. Denote their weighted absolute sum at fixed history by $\|P(U)\|$. The statement below also applies to each individual coefficient with its modulus. [Exact history identity](../intrinsic/iterated_cycle_body.md)

## Conditional norm bound

Fix every penultimate edge except $U_e$. Its occurrence in the last forest affects at most one $12$-component final block row of $Q_{(j)}$. Each forest path uses that edge at most once. On any unit-quaternion great circle both the adjoint edge and its inverse are trigonometric polynomials of degree at most two, including fixed left and right factors. Thus each of the twelve odd entries of the varying row $\chi_j-3^{-j/2}Q_{(j)}\lambda_0$ has degree at most two. Its local exponential in (1) contains each of these odd entries at most once. Its sixth power in the local bilinear is the highest possible. Consequently (1) takes values in the complete original exterior algebra and is a trigonometric polynomial of degree at most 24 in this edge. Fine Berezin integration is linear. The degree bound survives simultaneous extraction of every marked coefficient, including coefficients saturating a physical zero mode. Neither the mass, depth, number of other sources nor the size of the finest torus enters the degree.

Write the incoming 81-path mean $sV$ with $0\le s\le1$ and $V\in SU(2)$, choosing arbitrary $V$ at $s=0$. Let $d=\|U_e-V\|$ be the fundamental operator chord and $t$ the incoming stiffness. Relative to Haar the incoming gauge density is a constant times $e^{-tsd^2/2}$. Use $n=49$ and

$$
 C_n=\frac{\pi^2}{3}\left(\frac{\pi}{2}\right)^{n-1}(4n)^n,\qquad
 K=\max\left\{e,\ e^{1/2}C_{49}(\pi/2)^{51}
 \sum_{\substack{k\ge0\\\text{radial shells}}}(k+1)^{51}e^{-k^2/4}\right\}.
$$

For arbitrary exterior radii, all the specified coefficients together obey

$$
\begin{split}
 \int dH(U_e)\,e^{-tsd^2/2}\|P(U)\| e^{tsd^2/4}
 &\le K\int dH(U_e)\,e^{-tsd^2/2}\|P(U)\|,\\
 \int dH(U_e)\,e^{-tsd^2/2}\|P(U)\|{\bf1}_{d>u}
 &\le \min(1,Ke^{-tsu^2/4})
       \int dH(U_e)\,e^{-tsd^2/2}\|P(U)\| .
 \tag{2}
\end{split}
$$

The estimate includes the case where both sides vanish. To see the constant, on each radial circle multiply $P$ by $z^{24}$, $z=e^{i\theta}$, and interpolate the resulting vector polynomial of degree at most 48. For $0<\delta\le\pi/2$, choose a node in each of the 49 disjoint intervals of length $L=\delta/(4n)$ starting at $\delta/2+2kL$, $0\le k<n$, where $\|P\|$ is at most its interval average. On $[0,\Theta]$, $\delta\le\Theta\le\pi$, each interpolation numerator is at most $\Theta$ and the pairwise denominators have lower bound $2L|k-l|/\pi$. The triangle inequality in the full coefficient norm yields

$$
 \sup_{0\le\theta\le\Theta}\|P(\theta)\|
 \le \frac1L\left(\frac{\pi\Theta}{2L}\right)^{n-1}
                   \int_{\delta/2}^{\delta}\|P(\theta)\|\,d\theta .
$$

Integrate in angle with $\sin^2\theta\,d\theta$ and then over the axes. The larger angular cap costs at most $C_n(\Theta/\delta)^{51}$ times the smaller cap. For $ts\ge1$, partition the chord shells at multiples of $(ts)^{-1/2}$. A denominator ball costs at most $e^{1/2}$, the $k$th numerator shell costs $e^{-k^2/4}$, and converting the cap radii costs at most $[(\pi/2)(k+1)]^{51}$. If $ts<1$, use $d\le2$. These arguments establish (2) with the same explicit constant as in the scalar [conditional mismatch proof](../depth_two/physical_edge_tail.md). The norm itself need not be a polynomial.

For disjointly indexed penultimate edges in any prescribed finite set $I$, the quantities $t_e,s_e,V_e$ are fixed at the earlier history. Apply (2) for one edge while holding the remaining edges fixed and repeat. With $d\mu$ the full conditional positive gauge weight through the penultimate level this gives

$$
 \int d\mu\,\|P\|\prod_{e\in I}{\bf1}_{d_e>u_e}
 \le\prod_{e\in I}\min(1,Ke^{-t_es_e u_e^2/4})\int d\mu\,\|P\|.
 \tag{3}
$$

The same iteration gives an exponential moment cost $K^{|I|}$ for $\exp(\sum_{e\in I}t_es_ed_e^2/4)$. All factor bounds hold conditional on *any* earlier history, including a rough one. For the soft mark $1-\exp[-(d_e^2/u_e^2)^k]$, $k$ a positive integer, (2) gives a cost at most $\min(1,Kk![4/(t_es_eu_e^2)]^k)$ for $t_es_eu_e^2>0$, by the exponential series and $1-e^{-z}\le z$. These marks measure the mismatch to the incoming polar link. They do not estimate the dispersion of the 81 paths about their mean or decompose the 244-chord staircase rough event.

## Prescribed outgoing coarse gauge links

Fix an arbitrary subset of final gauge links and integrate the others. At most eight outgoing normalized kernels depend on any one penultimate edge, and only the prescribed ones remain. Write $t'$ for the greatest stiffness of those kernels. Since $Z(y)$ is the $SU(2)$ Haar average of $e^{y\operatorname{tr}(U)/2}$, its logarithmic derivative on $y\ge0$ belongs to $[0,1]$. At any real input mean $s'V'$ and prescribed output, each such kernel lies between $e^{-t'}/Z(t')$ and $e^{t'}/Z(t')$ when its stiffness equals $t'$; at smaller stiffness the same bounds follow by monotonicity of both endpoints. Therefore the ratio of the largest to smallest value of this product, as a function of the single penultimate edge, is at most the exponential of twice the sum of the stiffnesses of its affected prescribed edges, in particular at most $e^{16t'}$. Unprescribed neighbors integrate to one. If the extraction or marginal retains only distant coarse links, the factor is exactly one. The same conditional proof and iteration give (3) with each multiplier replaced by $\min(1,e^{16t'}Ke^{-t_es_eu_e^2/4})$. In particular a comparable weak-coupling outgoing stiffness can exhaust this estimate.

If $m\ge0$ and only the scalar is selected, the exact fixed-history body is nonnegative and (2)–(3) apply to that physical scalar law. For the full hierarchy the denominator on the right is its exact **integrated coefficient variation**. The physical signed scalar partition is a different normalization. No lower bound on an individual background Pfaffian or any saturated coefficient is used. The cap estimate is uniform in depth and volume; it supplies neither a covariance tree factor nor the spatial connected logarithm.
