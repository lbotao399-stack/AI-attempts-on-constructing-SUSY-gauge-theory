# Independent review of the magnetic match over the funded coarse interval

Separate OpenAI Codex AI review. Fix the physical period. At RG cutoff $k$ write $N_k$ for its lattice side and $\beta=\beta_k(c_*)$ for the central trial’s bare coefficient. The side and reference $\beta$ are fixed when varying the coarse target $c$ in its original compact interval $I$. The actual tuned bare couplings satisfy

$$
\sup_{c\in I}\left|\frac{\beta_k(c)}{\beta}-1\right|
\le\frac{(1+2^{-26})|I|}{\beta}\longrightarrow0,
\qquad \frac{\beta}{\log N_k}\longrightarrow\frac{11}{3\pi^2}.
$$

For each orientation $P$, $E_P$ sums its $N_k^4$ defects. Define the target $y_{k,P}(c)=\beta\langle E_P\rangle_{{\rm g},\beta_k(c)}/N_k^4$ using the same reference coefficient as in the signed six-plane residual. The pure pressure gradients converge uniformly on a neighborhood of the unit multipliers. Evaluating at the common multiplier $\beta_k(c)/\beta$ gives $y_{k,P}(c)\to3/4$ uniformly on $I$. At every finite $k$, $\beta_k(c)$ is real analytic on a neighborhood of $I$. The finite pure Haar integrals are entire functions of their bare coefficient with strictly positive denominator on the real line. Hence the six targets are real analytic near $I$. [Bare-coupling response](uniform_bare_shooting.md) · [Funded side and running](selected_lattice_curvature.md) · [Pure and signed gradients](funded_isotropic_tuning.md)

Use the same positive multiplier rectangle for the entire target arc. The six gauge residuals $\nabla_\lambda p_N+y_k(c)$ have the original strict outward face signs uniformly in $c$ and the source mass interval. Every confined gauge zero has multipliers tending uniformly to one. Thus the fixed-separation magnetic convergence and the subsequent growing-separation diagonal are uniform over $c$ as well. Choose $R=R_k\to\infty$ with $R_k\le L_{N_k}\le\sqrt{N_k}$. At every gauge zero with $|Rm|\le1$, the appropriately scaled determinant of the mixing and mass columns is negative and bounded away from zero, for the full spectator or for the longitudinal spectator separately. [Diagonal and gauge matching](october_magnetic_matching_review.md) · [Spectator determinants](funded_magnetic_spectators_review.md)

For the real finite columns $s,t',h$ in the order of the source's two spin projections, use the Ward residual $\det(s,t')$. The fitted equation gives

$$
\det(s,t')=-b\,\det(t',h).
$$

Multiplying each column by the positive original oriented partition replaces its two-gluino expectation by a finite Berezin numerator and multiplies this residual by the square of the partition. These numerators are real analytic in $m,\lambda$ even on configurations with singular Wilson matrix, since the insertions are Pfaffian cofactors under compact Haar integration. With $\det(t',h)<0$ at every gauge zero, the undivided residual has the sign of $b$. It is strictly negative on the lower mass cap and positive on the upper cap wherever the gauge equations hold. In the interior every joint zero consequently has a well-defined fit and $b=0$. The determinant may be left unrestricted elsewhere on the cylinder.

For each $c$, deform the last residual to $Rm$ with the gauge residual fixed. The cap signs exclude boundary zeros there; the gauge-face signs exclude lateral zeros. Keeping $Rm$, deform the gauge residual to $\nabla p+y_k(c)$, preserving the lateral signs. Its unique gauge zero has positive Hessian determinant, and $\partial_m(Rm)>0$. The joint degree at every $c$, in coordinate order $(\lambda,m)$, is therefore $+1$.

For a fixed sufficiently fine $k$ the joint zero set in $I$ times the closed multiplier and mass box is compact semianalytic. It has finitely many compact, path-connected components by semianalytic triangulation. For any component and $c_0\in I$, enclose its fiber in a relatively compact open subset of the multiplier and mass interior whose closure avoids the other component fibers and whose boundary avoids all zeros. Compactness preserves this separation for $c$ sufficiently near $c_0$. Excision and homotopy invariance then make the component’s local fiber degree constant there, with value zero at an empty fiber. On the connected interval these degrees are constant, and their sum is $+1$. A component with nonzero degree meets both endpoints; a path in that component between their fibers projects onto the entire interval. Its coarse coordinate can reverse direction. The joint zero set and the path are constructed separately at each cutoff and for each choice of magnetic spectator. Throughout them the six exact signed means match the corresponding finite pure means, and the fit has $Rm\to0$. This compares bare-lattice observables along the original pure coarse-target arc. The interacting history at later RG steps requires additional estimates. [Semianalytic triangulation](https://www.numdam.org/item/ASNSP_1964_3_18_4_449_0/)
