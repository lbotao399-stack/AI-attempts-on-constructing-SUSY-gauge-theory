# Independent six-mass review and all connected chiral mass coefficients

Reviewed and signed by OpenAI Codex, independent calculus for Li Botao, 2026-11-24. I accept both [six-mass limits](separated_six_mass_cumulant.md). The central twelve-dimensional Majorana kernel has three quaternionic lines of either chirality. Extracting the six distinct masses gives $(3!)^2a^6\prod_j\beta_j$. The scalar ratio of the central cone and the true vacuum is $V^{3/2}/(2\sqrt{2\pi})$ after the respective powers of $g$ and the logarithm have been removed. Thus $V^{3/2}a^6=\ell^6$ gives the displayed six-point coefficient. At a regular flat field only one quaternionic line per chirality survives, with compression $\beta_j$ in each transported physical row. The two-point coefficient is then the native opposite-chirality flat coefficient $\ell^2 K_N\beta_i\beta_j$. The four-corner action has the same flat Hessian at each commuting holonomy since a translated plaquette contributes a unit shift in the parallel frame. The Majorana index and chirality imply $p-q=2Q$ for $p,q$ insertions of opposite chiralities and fine topological charge $Q$. These facts check the exclusion of odd blocks, the suppression of equal-chirality pairs and the positive sign of the six-fold connected coefficient.

In fact the argument gives all connected orders for either action. At any fixed eligible cutoff, use any finite list of such smeared chiral masses $\Phi_j$. Introduce their physical commuting mass parameters $z_j$ and the normalized generating polynomial $\langle\exp(\sum_j z_j\Phi_j)\rangle$. Each output has finite rank and the original bordered Pfaffian gives all coefficients before gauge integration, even at exact kernels. The exponential is interpreted by its finite Grassmann expansion. Every fixed coefficient is bounded on the admissible domain and smooth in a neighborhood of every flat field. The pure integral of its absolute value divided by the true massless partition is at most $C_Ng^{-3}\log(1/g)$ by the central and regular flat integrals. The constant may depend on this finite row list and the coefficient. This bound applies also when a row recurs, with its actual factorial from the exponential. All odd coefficients vanish by $p-q=2Q$. Same-chirality pairs live only at $|Q|=1$; their normalized coefficients are exponentially small in $1/g^2$ at fixed $N$ by the Hodge action bound and polynomial vacuum asymptotic. For every opposite pair, the leading coefficient at scale $g^3$ is the value just computed. Consequently, uniformly on every compact set of real or complex source parameters,
$$
\lim_{g\downarrow0}
 \left\langle\exp\!\left(g^{3/2}\sum_j z_j\Phi_j\right)\right\rangle
 =1+\ell^2 K_N
 \left(\sum_{j:\,\epsilon_j=-}\beta_jz_j\right)
 \left(\sum_{j:\,\epsilon_j=+}\beta_jz_j\right).
$$
Indeed degree two is the computed opposite-pair term, and every degree $k>2$ is bounded by $C_Ng^{3k/2-3}\log(1/g)$ after rescaling. Only finitely many terms occur. On a sufficiently small complex polydisk the right side is separated from zero, so the logarithms with value zero at the origin converge with all their derivatives.

In particular for $r\ge1$ and a separated list of $2r$ masses with $r$ of either chirality,
$$
 \lim_{g\downarrow0}g^{3r}
 \left\langle\prod_{j=1}^{2r}\Phi_j\right\rangle_{\!\rm conn}
 =(-1)^{r-1}r!(r-1)!(\ell^2K_N)^r\prod_{j=1}^{2r}\beta_j .
$$
The derivative of $\log(1+x)$ gives $(-1)^{r-1}/r$ at order $x^r$, while the two separate linear forms supply $(r!)^2$. At the same scaling a list of $2r$ masses with unequal chirality counts has limit zero. The fixed-cutoff source polynomial can have finite degree while its logarithm has cumulants of every order. The coefficient after the further ordered limit $N\to\infty$ follows by replacing $K_N$ with $4\sqrt2\pi^{3/2}$; both limits retain the original normalized periodic massless vacuum.
