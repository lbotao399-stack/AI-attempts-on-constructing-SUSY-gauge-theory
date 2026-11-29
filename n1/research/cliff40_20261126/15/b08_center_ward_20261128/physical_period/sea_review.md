# Independent review of the full vacuum Pfaffian probes

OpenAI Codex, 29 November 2026.

**Wilson operator and normalization.** Write $V=N^4$ for the number of sites, $D=D_W(m)$ for the full $12V$-dimensional Wilson matrix at bare mass $m$, and $A=D^\dagger D$. In the pinned basis the ordered product of the four Euclidean gamma matrices is

$$
\gamma_5=-\begin{pmatrix}0&I_2\\ I_2&0\end{pmatrix},
\qquad D^\dagger=\gamma_5D\gamma_5 .
$$

Thus two swaps of the six-component spin-colour halves in [the recurrence](sea_trace.hpp) apply $A$ with both minus signs cancelled. For the original oriented vacuum Pfaffian $\operatorname{Pf}(CD)/\operatorname{Pf}(C)$, its squared modulus is $|\det D|$. Therefore its log modulus is $\frac14\operatorname{Tr}\log A$. This uses the full gauge field. If the certified spatial lower bound is $g$ and $g+m>0$, then $A\ge(g+m)^2 I$. Continuing to large positive mass on the same field fixes the Pfaffian sign as positive. [Spatial bound](spatial_review.md)

**Exact first trace.** For periods $N\ge3$, the eight nearest-neighbour sites in a given Wilson row are distinct from one another and from the row's site. Each hopping block has squared Frobenius norm $2\cdot3=6$, the spin projector rank times the colour rotation dimension. Each diagonal block contributes $12(4+m)^2$. Hence

$$
\frac{\operatorname{Tr}A}{12V}=(4+m)^2+4.
$$

Call this mean $\mu$. A normalized probe $q$ with independent uniform entries from $\{1,-1,i,-i\}/\sqrt{12V}$ has $\mathbb E(qq^\dagger)=I/(12V)$. The [quadrature replay](sea_quadrature.py) subtracts $(q^\dagger A q-\mu)/\mu$ from the projected logarithm and multiplies by $3V$. Its expectation under that probe law is the full log modulus. Reporting a deterministic pseudorandom seed makes the selected vector reproducible. A fixed-field sampling interpretation uses noise independently selected from the gauge history. Exponentiating a noisy log estimate generally gives a biased estimate of the Pfaffian.

**Quadrature direction.** In exact arithmetic a normalized Lanczos start induces a positive spectral probability measure on the eigenvalues of $A$. With $k$ Gauss nodes the log-integration remainder (integral minus rule) has the sign of the derivative of order $2k$, which is negative. For $k$ left-Radau nodes including a lower endpoint $a$, the remainder has the sign of the derivative of order $2k-1$, which is positive: its remaining integral factor is $(x-a)$ times a squared polynomial. Thus Gauss is upper and left Radau is lower for the projected log. The same scalar control is subtracted from both. The code chooses $a=(g+m)^2/4$, strictly below the spectral floor. Eliminating the leading $k-1$ rows of the Jacobi matrix minus $aI$ gives the final diagonal $a+\beta_{k-1}^2/p$, where $p$ is the last leading elimination pivot and $\beta_{k-1}$ the last off-diagonal entry. This places the required node at $a$.

The spatial certificate applies to the exactly normalized stored quaternions. The Lanczos matrix-vector product uses the stored binary64 link formula and rounded mass directly. The recurrence lacks outward error bounds for these coefficients, matrix-vector products, loss of orthogonality and the tridiagonal eigensolve. Its two reported values are numerical evaluations of the exact-arithmetic projection bounds. Their width measures quadrature separation; a finite probe average has an additional sampling error. A per-field interval for the full Pfaffian would require control of both errors. The driver may stop after the first diagonal entry on numerical near-breakdown. The reviewed replay excludes a one-node row.

**Independent checks.** I verified the gamma product and reran the direct $972\times972$ comparison at period three. Three probe vectors at each of the two masses passed against the full spectral decomposition. These are comparisons of the six controlled quadratic forms. I also reconstructed a Jacobi matrix by exact polynomial orthogonalization for eigenvalues $(1,9,25,45)$ with spectral weights $(1,4,1,4)/10$. With left node $1/2$, control mean 20 and scale 3, the exact controlled projection lies in $(7540/1000,7541/1000)$. Both two- and three-node rules bracketed it and full four-node Gauss agreed within $10^{-13}$. Finally, enumerating all 16 unnormalized two-component phase probes on a Hermitian matrix with off-diagonal entry $1+i$ gives the trace as its exact mean and variance four. Closing the quadrature interval for one probe can therefore leave nonzero trace-sampling uncertainty. [Full Wilson test](check_sea.py)
