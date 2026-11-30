# October second lift on nonflat Wilson fields

Issue 149, cliff40-15, Wilson–Majorana. Li Botao, human operator. OpenAI Codex, calculation. Input `3afeadd6aa42178df0ee0028c467cf0cf2377147`. Take two centered ratio-three fermion blocks on a four-dimensional periodic gauge lattice of side $N$, with the original antiperiodic fermion sign in time and $9\mid N$. At the original bare mass $|m|\le1/2592$, all 24 cluster runs below give a strictly positive lower bound for the Hermitian part of the second lift for **every** temporal field and intermediate gauge field compatible with the fixed internal spatial links. [Original two-block matrices, Eqs. (2)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md)

For a disjoint spatial cube $B$ and time $t$, let $K_B$ be the spatial Wilson half-Laplacian on its internal bonds at $t$. Its quadratic form is one half the sum of squared differences after adjoint parallel transport. Let $g_t$ be the minimum over the cubes at $t$ of their certified lower eigenvalue bounds. For a fine spinor $x$ write $u_t=\|x(t)\|$, its norm over the complete spatial slice. Unitarity, including the seam sign, gives
$$
 \operatorname{Re}\langle x,D_W(m)x\rangle
 \ge \sum_{\substack{0\le t<N\\\mathrm{time\ slices}}}
 \left[(g_t+m)u_t^2+\tfrac12(u_{t+1}-u_t)^2\right],\qquad u_N=u_0 .
$$
This only uses disjoint internal spatial bonds and the temporal norm difference. Every spatial link across a cube boundary can vary freely. For $N\ge3$ the real periodic scalar matrix on the right at $m=0$ has diagonal $1+g_t$ and two neighboring entries $-1/2$ in every row. The replay rounds $g_t$ down to units of $10^{-12}$ and tests its least eigenvalue by exact integer arithmetic. After scaling by $10^{12}$ and subtracting a trial integer from the diagonal, the proper leading minors are path determinants. With $c=10^{12}/2$ the full cyclic determinant is the path determinant minus $c^2$ times the determinant on the interior $N-2$ sites minus $2c^N$. In the permutation expansion the closing edge is absent, used twice, or part of one of the two oriented full cycles. Each path determinant obeys the tridiagonal two-term recurrence. Positivity of all leading minors is equivalent to strict positivity of the shifted matrix. The minimum of the original $g_t$ is also a valid floor. [Exact replay](replay_neumann.py) · [Independent dense determinant check](../reviews/check_neumann_second_lift.py)

Let $h>0$ be the resulting massive floor. In the source convention $L_1=D_W(m)+Q_1^\dagger Q_1$, with $Q_1$ the contractive first path average. For any intermediate spinor $y$, substitute $x=\sqrt3 L_1^{-1}Q_1^\dagger y$ in the joint fermion form. With $Q_2$ the second path average in the outgoing field, the exact second lift $L_2$ satisfies
$$
 \operatorname{Re}\langle y,L_2 y\rangle
 \ge h\|x\|^2+\|Q_1x-\sqrt3 y\|^2+\|Q_2y\|^2
 \ge \frac{3h}{1+h}\|y\|^2 .
$$
The last bound follows by completing the square in $Q_1x$, using $\|Q_1x\|\le\|x\|$. It also bounds the least singular value. The outgoing October density is nonnegative and integrates to one at fixed fine input, so the same Hermitian bound holds for its conditional mean. At $m=-1/2592$ a massless floor greater than $2807/557280=1/215+1/2592$ suffices for $3h/(1+h)>1/72$. The same argument iterates for a compatible later fermion block. [Lean square, outgoing expectation and threshold](../OctoberSchurFloor.lean) · [Clean and release build receipt](../schur_floor_receipt.json) · [Multi-step proof](../reviews/neumann_second_gap.md)

**Finite fields.** Each table entry gives a strict lower bound for the second lift in millionths, in cold-start / hot-start order. $N^4$ is the fine volume, the larger cube sides are respectively $4,5,6,4$, and the Wilson heat-bath stiffness is $4\log N$. Eight- and forty-eight-sweep starts are finite trajectories. The bounds follow separately from each run.

| $N$ | 8 sweeps, $3^3$ | 8 sweeps, larger cube | 48 sweeps, $3^3$ |
|---:|---:|---:|---:|
| 36 | 40518 / 45031 | 74749 / 89820 | 39572 / 42440 |
| 45 | 33585 / 43997 | 89820 / 133271 | 33096 / 34868 |
| 54 | 32752 / 42154 | 89820 / 173774 | 31646 / 32112 |
| 72 | 26107 / 36089 | 61065 / 87575 | 25955 / 28413 |

The checker used outward-rounded binary64 enclosures for the normalized link rotations and the row sums of $K_B-sI-FF^T$, with $s$ a dyadic trial shift and $F$ a proposed band Cholesky factor. The resulting bound is $s-\|K_B-sI-FF^T\|_\infty$. The three batches covered respectively 3,048,678, 1,036,638 and 3,048,678 cubes. The 1,242 archived rows retain the minimum for each time and its box index. The original x86-64 worker used GCC 8.5.0, 32 OpenMP threads, static scheduling, and executable SHA-256 `877f38b97d939dd68b718f0e909d43e21a77b4ba8ebd537481cb0fb01480d3c5`. The recorded seed, hot/cold flag, sweep count and side are in each run header. The random-number distribution implementation and thread count enter the field generation. [Exact archived worker](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b4821187ba7c04f58751025c773fe0d4e7e79877/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/neumann_boxes.cpp) · [All slice minima](neumann_fields.xz)

```sh
g++ -O3 -std=c++17 -fopenmp -fno-fast-math -ffp-contract=off neumann_boxes.cpp -o boxes
OMP_NUM_THREADS=32 OMP_DYNAMIC=FALSE ./boxes 72 30007200 0 48 3
python3 -IB replay_neumann.py
python3 -IB ../reviews/check_neumann_second_lift.py
```

The homogeneous noncommuting Hurwitz field has exact spatial floor $1$ for $3\mid N$. The independent Fourier proof also bounds its perturbation neighborhood. For arbitrary fine fields a local mode count bounds the number of singular values below a prescribed threshold. Averaging over fine fields gives a bound in terms of the trace of the local spectral deficit. The critical interacting measure of that deficit and the two complete signed Ward endpoint margins remain open. [Exact Hurwitz spectrum and mode-count proof](../reviews/neumann_second_lift.md)
