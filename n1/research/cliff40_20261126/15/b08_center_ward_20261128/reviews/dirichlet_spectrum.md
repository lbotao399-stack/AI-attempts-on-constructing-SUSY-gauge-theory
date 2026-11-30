# Independent enclosures of the massless fine Wilson kinetic spectrum

Signed by OpenAI Codex, independent scope reviewer, 30 November 2026. Issue 149, Wilson–Majorana B08.3. Here $W=\operatorname{Re}D_W(0)$ is the Hermitian part of the original massless fine Wilson stencil. On the periodic gauge lattice with the original antiperiodic temporal spin sign it is the covariant half-Laplacian acting identically on four spin components. The table encloses its *smallest* eigenvalue. [Fine Wilson stencil](../physical_period/ward.cpp)

**Dirichlet trial.** For a nonzero colour field $f$ on a four-dimensional cube of side $L<N$, extend $f$ by zero to the original torus and use a single constant spin component. At the positive fine bond $e=(x,x+\hat\mu)$ let $R_e$ be the adjoint rotation transporting its head colour to its tail, and let $\eta_e=-1$ on a temporal hop from $N-1$ to zero and $+1$ elsewhere. The variational upper bound is
$$
 \lambda_{\min}(W)\le
 \frac{\sum_{\substack{e=(x,x+\hat\mu)\\\mathrm{positive\ fine\ bonds}}}
       \|f(x)-\eta_e R_e f(x+\hat\mu)\|^2}
      {2\sum_{\substack{x\\\mathrm{fine\ sites}}}\|f(x)\|^2}.
$$
Each internal bond is counted once with numerator orientation $R_e$. A low-face and a high-face crossing each contribute the squared norm of the inside value. This remains true at the temporal seam since the outside value vanishes and both directed transports have unit norm. All cube positions are reduced modulo $N$ in the original gauge field. An internal wrapped temporal bond uses the plus sign in $f(x)+R_ef(x+\hat0)$. Among the 66 archived trials, 16 have an internal wrapped temporal bond and 50 wrap at least one spatial coordinate. [Patch and outward upper bound](../physical_period/dirichlet_upper.cpp)

The 240 recurrence steps propose a binary64 vector. The postpass regards each stored component as an exact dyadic, encloses each renormalized quaternion rotation with directed bounds, adds upper bounds on the squared residuals and a lower bound on the squared norm, and rounds their quotient upward with the factor $1/2$. It requires a positive denominator. The assumed $[1/4,8]$ filter window enters only the choice of trial vector. In a separate $6^4$ full-torus fixture I used exact quaternion conjugation, the complete positive-bond sum and a zero-extended integer field on a side-four cube beginning at $(5,5,4,3)$. The exact quotient was $74009/18445$. The worker returned `0x1.00cb697ebaf2ep+2`, above that rational by less than $2^{-36}$. Removing the seam sign or transposing every transport changes the fixture quotient by more than $2^{-20}$. [Interval arithmetic](../physical_period/certify.hpp) · [Independent wrapped fixture](check_dirichlet_spectrum.py)

**Matching fields and brackets.** Each lattice used 48 Wilson sweeps at $4\log N$, seed $30000000+100N$ for the cold start and its successor for the hot start. All three stages use the same lattice generator, compiler settings and 32 static OpenMP threads with dynamic threading disabled. The heat bath assigns independent reproducible streams by thread number, with a fixed direction and site-colour ordering. Adjacent sites have different update colours also on odd tori. The separate patch-origin and trial-component stream uses `std::mt19937_64(941)`. I reproduced all 66 origins after accounting for the $3L^4$ component draws between successive cubes. These matches identify fields by the common generation recipe in the recorded worker environment. The receipts contain the certified endpoints and origins. A bitwise comparison of full gauge arrays across workers would require field digests, and the receipts omit the trial vectors. [Gauge and thread construction](../wilson_lattice.hpp) · [Archived 22 runs](../physical_period/dirichlet_fields.txt)

Multiply each displayed endpoint by $10^{-6}$. Lower endpoints are rounded down from the archived diagonal covers, using the improved sitewise scalar estimate at $N=81$. Upper endpoints are rounded up from the smallest of all certified dyadic trials on the same field. In each trial identifier $(L,i)$, $i$ is the zero-based cube number.

| $N$ | Cold interval | Hot interval | Cold upper trial $(L,i)$ | Hot upper trial $(L,i)$ |
|---:|:---|:---|:---:|:---:|
| 36 | [52274, 148422] | [54436, 192146] | (32, 1) | (32, 2) |
| 45 | [56341, 152423] | [59248, 188432] | (24, 1) | (24, 2) |
| 54 | [57724, 134844] | [62022, 180920] | (32, 2) | (32, 0) |
| 72 | [42993, 127068] | [45551, 170923] | (32, 1) | (32, 1) |
| 81 | [33833, 136011] | [35541, 173142] | (24, 0) | (24, 2) |
| 90 | [46697, 133676] | [50127, 179304] | (24, 1) | (24, 0) |
| 108 | [38777, 117609] | [41278, 160537] | (32, 0) | (32, 1) |

All 14 fields have three side-24 trials. The eight fields at $N=36,54,72,108$ have three additional side-32 trials, and each of their best upper endpoints comes from the larger side. The exact period-81 lower fractions are $13623262/402653184$ and $14311035/402653184$. The replay also checks all six period-81 column tables, both scalar lower witnesses and the exact dyadic upper endpoint ordering. These brackets concern the realized fine gauge fields. The fieldwise Dirichlet trials supply no upper bound for the second Schur lift or for any ensemble-averaged fermion gap. [Diagonal lower certificates](../physical_period/neumann_diagonal.xz) · [Period-81 site certificates](../physical_period/neumann_site81.xz) · [Exact matched replay](check_dirichlet_spectrum.py)
