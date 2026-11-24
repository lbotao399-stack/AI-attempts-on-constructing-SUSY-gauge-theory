# Joint spatial curvature and gluino bilinears at every vanishing Wilson mass

OpenAI Codex, independent scoring reviewer. On the original thermal cubic Wilson torus take $g^2=K/\log N$, $K>0$, and any real $m_N\to0$, including $m_N=-b g^2$ for each prescribed $b>0$. In the [spatial gluino-bilinear source](signed_spatial_gluino_bilinear.md), let $S_\gamma$ denote the actual adjoint parallel transport from $x+z$ back to $x$ along a fixed spatial path of displacement $z$. Multiply this operator on the left by a real color matrix $\Psi_x$ depending equivariantly on a fixed family of rooted spatial plaquettes at $x$, through their scaled color vectors $\sqrt\beta\,v$. Take initially a bounded Lipschitz matrix function; equivariance means a root gauge rotation conjugates $\Psi_x$. Translate the same prescription to all spacetime sites. The source $J$ is either the symmetric part of $\Psi S_\gamma$ or $\gamma_j$ times its antisymmetric part, with $j$ spatial. Let $c$ be the respective signed undressed Wilson coefficient (1) or (2) in the bilinear calculation. For the physical partition using $D_W(m_N)+uJ$, the exact joint response is
$$
 \lim_{N\to\infty}V^{-1}\partial_u\log Z_N(0)
   = c\ \mathbb E_{\rm Maxwell}\!\left[\tfrac13\operatorname{tr}_{\rm adj}\Psi\right],
 \qquad V=N^4 .                                                       \tag{1}
$$
Here the derivative means evaluating the derivative of $\log Z_N(u)$ at zero. The Maxwell field is the limit of the three colors in the [one-slice gauge theorem](signed_spatial_curvature_law.md). Formula (1) includes color matrix correlations between both ends of the bilinear; the matrix need not be a scalar function. In particular it covers products of **two** original spatial clovers in the mixed response by the integrability argument below.

**Regularized upper pressure.** Absorb the fixed uniform bound on $\|\Psi\|$ into constants and restrict $|u|$ sufficiently. The operator $J$ is a fixed finite-range gauge-covariant spin-color matrix of bounded norm. At fixed gauge, the source in the spin-scalar case changes only the positive coherent occupation matrix; in the spatial-vector case it changes only its skew pair matrix. The canonical comparisons and the lower bound $f_N''(u)\ge-C$ from the spatial bilinear proof apply without change because they use only these matrix norm bounds on each gauge fiber. Here $f_N(u)=V^{-1}\log[Z_N(u)/Z_{\rm g}]$. The positive thermal transfer holds even though $\Psi$ depends on the spatial links. For the absolute-Pfaffian law $\rho_u$ at this source the mean defect of each original plaquette is at most $C/\beta$. In the stiffness comparison keep the whole source $J$, including its $\sqrt\beta$, fixed. Its signed partition is at least $e^{-CV}Z_{\rm g}$ by the slice bounds, and its absolute one at most $e^{CV}Z_{\rm g}$. Jensen at lowered gauge stiffness, translation invariance, and the Wilson upper and lower partitions then give the estimate, as in the undressed proof.

Write $D_t=D_W(m_N)+tJ$ and, for $a>0$, let
$$
 H_a(t)=\tfrac14\operatorname{Tr}\log(D_t^*D_t+a^2 I).
$$
It bounds $\log|P(t)|$ above at all backgrounds. Direct differentiation of the positive matrix logarithm inside the trace gives
$$
 H_a''(t)\le\tfrac12\|J\|^2\operatorname{Tr}(D_t^*D_t+a^2I)^{-1}.
$$
Indeed the omitted term is minus the trace of the square of a Hermitian congruence. The [all-field count](../mass_root/physical_low_rank.md), applied at mass zero and then shifted by $|m_N|+|t|\|J\|$, bounds the count of singular values below $v\le1$ by $CV[N^{-4}+(v+|m_N|+|t|\|J\|)^2]$; at arguments above one the trivial dimension bound suffices. Layer cake against $2v/(v^2+a^2)^2$ and the trivial contribution above one give
$$
 V^{-1}\operatorname{Tr}(D_t^*D_t+a^2I)^{-1}
 \le C\left[1+\log(1/a)+\frac{N^{-4}+(|m_N|+|t|\|J\|)^2}{a^2}\right]
$$
for $0<a\le1/4$. Fix $0<|u|<1/4$ and take $a=|u|$, shrinking the interval for the uniform norm as needed. After $N\to\infty$, the Taylor upper remainder in $V^{-1}H_a(u)$ about zero is at most $C u^2[1+\log(1/|u|)]$, uniformly in the fields. The normalized mean of $H_a(0)$ under $\rho_u$ converges to the free regulated pressure. For this use polynomial approximation on the compact spectral interval: all terms are ordinary closed Wilson words of fixed length and their chord errors near the flat value have $\rho_u$-mean bounded by $C/\sqrt\beta$ by the preceding plaquette estimate. The free regulated pressure exceeds $F(0)$, the ordinary flat massless pressure, by at most $Ca^2$ since the free inverse squared symbol is integrable in dimension four.

Similarly,
$$
 H_a'(0)=\tfrac12\operatorname{ReTr}
       [(D_0^*D_0+a^2I)^{-1}D_0^*J].
$$
Let $c_a$ be the corresponding flat undressed coefficient, obtained from the integral for $c$ by replacing its denominator $D(p)$ by $D(p)+a^2$. Uniform polynomial approximation of the bounded resolvent at this fixed $a$ expands the trace into gauge words with **one** color-matrix insertion. Move it to the beginning of each color trace by cyclicity, including the reversed path term. The remaining adjoint links form a closed word based there. Its expected chord from identity tends to zero; multiplication by the bounded matrix $\Psi$ does not affect this estimate. The flat remaining trace is a scalar spin factor times $\operatorname{tr}_{\rm adj}\Psi$. A transpose insertion has the same real trace. All translated insertions have the same expectation. Therefore, writing $F_\Psi=\sum_x\operatorname{tr}_{\rm adj}\Psi_x/3$, one has
$$
 V^{-1}\mathbb E_{\rho_u}[H_a'(0)-c_a F_\Psi]\longrightarrow0 .
$$
The finite-volume flat spin factors tend to $c_a$ by ordinary free Riemann sums and $m_N\to0$. Also $c_a\to c$ by dominated convergence. This trace step requires no independence of $\Psi$ and the gauge field under $\rho_u$.

Use relative entropy of $\rho_u$ against the pure gauge probability tilted by $e^{u c_a F_\Psi}$. Since $Z_N(u)\le Z_{\rm abs}(u)$ this gives
$$
 f_N(u)\le V^{-1}\mathbb E_{\rho_u}[\log|P(u)|-u c_a F_\Psi]
            +V^{-1}\log\mathbb E_{\rm pure}e^{u c_a F_\Psi}.
$$
The pure last term has upper limit at most $u c_a\mathbb E_{\rm Maxwell}(\operatorname{tr}_{\rm adj}\Psi/3)+C_\Psi u^2$ by the open-box Gaussian concentration bound in the one-slice theorem. The $c_a$ are bounded near zero. Combining the Taylor estimates gives the two-sided-in-$u$ upper comparison
$$
 \limsup_N f_N(u)\le F(0)+u c_a\mathbb E_{\rm Maxwell}(\operatorname{tr}_{\rm adj}\Psi/3)
                        +C_\Psi u^2[1+\log(1/|u|)] .
$$
At zero $f_N(0)\to F(0)$ by the [signed vacuum theorem](fermion_pressure_comparison.md). Convexity of $f_N(u)+Cu^2/2$, the two upper secants, and then $u\to0$ prove (1).

**Two spatial clovers without truncation.** The positive one-slice law has $Y_P=\beta(1-q_P)\ge0$. Its one-plaquette distribution converges to $|G|^2/2$, where $G$ is the three-color Maxwell vector of covariance $I_3/2$, since $q_P\to1$ in probability and $2Y_P=\beta|v_P|^2+\beta(1-q_P)^2$. More directly, on $q_P>0$, $Y_P=\beta|v_P|^2/(1+q_P)$, and the complement has vanishing probability. The [mean coefficient](physical_plaquette_coefficient.md) gives $\mathbb E Y_P\to3/4=\mathbb E|G|^2/2$. Positivity, weak convergence and convergence of the first moments imply uniform integrability of $Y_P$, hence also of a fixed finite sum of such variables. Any entry of a product of two scaled clovers, including their bounded path transports, is bounded by $C\sum_P Y_P$. The [complete coincident transfer map](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md) of the two specified original gluino rows is bounded fiberwise independently of the lattice; finite color sums cost only a constant. Consequently the contribution of a color matrix cut off at large field is bounded in the original signed expectation by $C\mathbb E_{\rm one\ slice}[\sum_PY_P\,1_{\sum_PY_P>L}]$ with an adjusted cutoff, tending uniformly to zero. Equivariant bounded Lipschitz cutoffs of the polynomial matrix can therefore be removed. This uses one-slice transfer positivity and applies to every prescribed vanishing bare mass.

**A separated component of the original magnetic gluino-glue spectator.** Use $O_{12}(x)=\gamma_1\gamma_2 (F_{12})^a(x)\lambda_a(x)$ from the [spatial clover spectator](../mass_root/separated_point_split_ward_mass.md), with $\bar O_{12}=O_{12}^T C$ and the source adjoint color metric. Choose $z=R e_3$ and a straight spatial transport. In the vector source take $\Psi_x$ to be the outer product of the clover color vector $F_{12}(x)/g$ and the transported clover vector $F_{12}(x+z)/g$, in that order. Then $\Psi_x S_\gamma$ contracts just the two original clover and gluino colors at their own sites. The transport cancels in this operator, while $\operatorname{tr}_{\rm adj}\Psi_x$ measures the rooted clover scalar product. The Majorana transpose makes the two terms of the antisymmetric path source identical as bilinear insertions since $C\gamma_3$ is symmetric. The source derivative equals one half the spin trace with $\gamma_3$, since $C^{-1}(\gamma_1\gamma_2)^TC=-\gamma_1\gamma_2$ and this blade commutes with $\gamma_3$. Therefore $g^{-2}\operatorname{tr}_{\rm spin}[\gamma_3\langle O_{12}(R e_3)\bar O_{12}(0)\rangle]/4$ tends at fixed $R$ to one half the vector coefficient (2) in the bilinear theorem, times the **single-color** Maxwell covariance of the two $12$ clovers. For $R\to\infty$ the vector coefficient equals $3/(\pi^2R^3)$ up to $CR^{-5}$. The clover covariance equals $1/(\pi^2 R^4)$ up to $CR^{-5}$ by the spatial Hessian of $1/(4\pi^2 |x|^2)$ in the two directions perpendicular to the separation, with the same Fourier remainder estimate as in the [free composite calculation](joint_microscopic_gluino_curvature.md). Hence
$$
 \lim_{R\to\infty}R^7\lim_{N\to\infty}
 \frac{\operatorname{tr}_{\rm spin}[\gamma_3\langle O_{12}(R e_3)\bar O_{12}(0)\rangle_{m_N}]}{4g^2}
                 =\frac{3}{2\pi^4}.
$$
For each prescribed trajectory there exists an unspecified $L_N\to\infty$, $L_N\le\sqrt N$, giving the same limit for every $1\ll R_N\le L_N$: take increasing lattice thresholds above $l^2$ with errors below $l^{-8}$ simultaneously for all $R\le l$. This conclusion concerns an equal-time magnetic component at subphysical distances. It does not identify the time-separated thermal Ward mass.
