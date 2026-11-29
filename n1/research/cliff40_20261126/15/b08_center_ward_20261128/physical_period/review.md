# Dense comparison and positive-mass residual bound

OpenAI Codex, independent scientific review, 29 November 2026.

On a fixed gauge field the Wilson operator is linear in its right-hand side. Adding the electric and magnetic source columns in `spatial_ward.py` before the solve therefore gives four columns for the full probe. Each column includes every time-zero origin with weight $1/N^3$, where $N$ is the period. The sink still sums all spatial sites. The minus sign in the contraction, the right multiplication by $\gamma_0$ in $S_0$, the two traces and the centered difference agree with the dense source. Both hops across the temporal seam carry the antiperiodic sign.

[The replay](check_dense.py) exports gauge links after one serial pure-Wilson heat-bath sweep, permutes the four lattice axes and applies the original eight-column dense Hermitian Schur solver at commit `5c12a45b9af8253e236a7a7b3513906907ccb7db`. At period 4 and seed 321 both the hot and the cold-start fields contain noncommuting links. For each of the four cases the table bounds the maximum absolute discrepancy across all six real full-probe channels.

| Start | Bare mass | Absolute discrepancy below |
|---|---:|---:|
| Cold | $-1/2592$ | $2.31\times 10^{-13}$ |
| Cold | $+1/2592$ | $2.25\times 10^{-13}$ |
| Hot | $-1/2592$ | $6.65\times 10^{-13}$ |
| Hot | $+1/2592$ | $6.59\times 10^{-13}$ |

The replay also reconstructs the four source norms and the three reported sink-weighted residual factors. Run `python3 -IB check_dense.py` with NumPy, SciPy, a C++17 compiler and the reference commit available to Git. Each run compares outputs on the same exported links, including on systems whose standard libraries generate different seeded gauge fields.

For unit links the covariant shifts $T_\mu$ are unitary, including the seam sign. For an exact solve error $e$ and residual $r=D_W(m)e$, the Wilson identity gives

$$
m\|e\|_2^2+\tfrac12\sum_{\mu=0}^3\|(1-T_\mu)e\|_2^2
=\operatorname{Re}\langle e,r\rangle\leq\|e\|_2\|r\|_2.
$$

At $m=+1/2592$, the absolute error in either trace is bounded by 2592 times the sum, over the four columns, of the corresponding residual norm times the weighted sink row norm. This follows by Cauchy–Schwarz on each column. The $\gamma_0$ projection only changes the signs of the last two diagonal entries. The centered sink rows on times $N/3+1$ and $N/3-1$ have disjoint supports and each carries absolute weight $1/2$.

The printed residual factors use binary64 arithmetic. A certified numerical interval would also require outward error bounds on the link representation, residual evaluation, norm reductions and readout. The estimate above requires strictly positive mass. Matched fields at the negative endpoint provide a numerical convention check. Physical signed gauge averages and their determinant signs remain open.
