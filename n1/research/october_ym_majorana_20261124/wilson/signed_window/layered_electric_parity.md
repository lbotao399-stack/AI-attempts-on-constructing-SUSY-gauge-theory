# The ground parity upper bound with a mean-square electric estimate

For the [original Wilson ground and thermal transfers](quantitative_ground_parity_upper.md) the fine-unit ground splitting and the one-step deficit of the odd Dirichlet-profile trial operator both obey the upper bound $C(|m|+\beta^{-1/6})$ for sufficiently small $|m|$ on logarithmic spatial refinement. The rectangular thermal probability and energy window in that calculation have the same improved parameter, at every temporal period $n\ge\max(3,\log\beta)$. The improvement uses the second moment of the electric cutoff on the state.

Keep the prior calculation's spatial side $R$ for the trial and its positive electric operator $J$ with $\mathbb E J^2\le C R^3/\beta$. Write $\Phi$ for the unit Hilbert–Schmidt boundary in the electric representation; this moment is measured in its left state. Every interacting spin block of the odd unitary $B$ changes $J$ by at most $s=C_0\sqrt R/\beta$, choosing $C_0$ from the three tree paths. Partition the output of $J$ into $[0,2s)$ and consecutive dyadic intervals $[2^l s,2^{l+1}s)$ for integers $l\ge1$. Keep all whole intervals ending at most $a_0=c/\sqrt R$ with $c>0$ fixed sufficiently small, and denote their joint projection by $P$. Its upper cutoff is between $a_0/2$ and $a_0$ once $s/a_0\to0$. For one kept output interval $I$ let $b_I$ be its upper endpoint and enlarge it concentrically by distance $s$ at both ends, truncated at zero, to form $I^+$. Only incoming states in $I^+$ can reach $I$. The enlarged intervals have uniformly bounded multiplicity. For every $j\in I^+$ one also has $b_I\le 2j+4s$.

As in the [electric conjugation estimate](quantitative_ground_parity_upper.md), for nonzero blocks from $I^+$ to $I$ the absolute change of the half log electric eigenvalue is at most $C(\sqrt R\, b_I+R/\beta)$. The proof sums adjacent Bessel ratios over at most $9R$ changed links and bounds the sum of their normalized dimensions by Cauchy–Schwarz. The clipped dimension is the actual one there since $b_I+s<1/2$. The Fourier multiplier for $e^t-1$ restricted to this band has norm bounded by $C(\sqrt R\,b_I+R/\beta)$ on the entire rectangular block, as the bound is at most one by the choice of $c$. The upper cutoff of the altered electric logarithms agrees with the true one on both ends. With $K_\beta$ the original electric convolution, sum the squared errors on orthogonal outputs to obtain
$$
 \begin{aligned}
 \|P(K_\beta^{1/2} B K_\beta^{-1/2}-B)\Phi\|_{\rm HS}^2
 &\le C\sum_{I\;\mathrm{kept}}(R b_I^2+R^2/\beta^2)
                          \|1_{I^+}(J)\Phi\|_{\rm HS}^2  \\
 &\le C\big[R\mathbb E J^2+R s^2+R^2/\beta^2\big]
 \le C R^4/\beta .
 \end{aligned}
$$
This also proves the bound on the actual domain of the electric inverse acting on the boundary, by the finite-sector compression in the cited calculation. The squared norm lost from $B\Phi$ beyond $P$ is at most $\|1_{J>a_0/3}\Phi\|_{\rm HS}^2\le C R^4/\beta$: the complementary output requires this input and $B$ is unitary. Hence $\|P B\Phi\|_{\rm HS}\ge1-C R^4/\beta$. Combining with the prior Fock conjugation error and the variational identity gives an opposite-parity singular-value lower bound
$$
 1-C\big[|m|+R^{-1}+R/\sqrt\beta+R^2/\sqrt\beta+R^4/\beta\big].
$$
At $R=\lfloor\beta^{1/6}\rfloor$ the last two terms are at most $C\beta^{-1/6}$ and $C\beta^{-1/3}$ respectively, and $s/a_0\to0$. Taking the logarithm gives the ground estimate. The electric thermal boundary has the same moment uniformly in the stated rectangular periods. The reflected-square log-convexity used in the cited proof therefore gives $1-C_B(1)\le C(|m|+\beta^{-1/6})$ on that actual thermal state, and its detailed-balance and parity estimates follow there. This upper bound is in fine energy units.
