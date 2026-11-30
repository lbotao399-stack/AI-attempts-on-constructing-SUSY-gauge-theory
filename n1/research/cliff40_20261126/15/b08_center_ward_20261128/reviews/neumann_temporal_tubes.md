# Independent review of the temporal-column certificates

Signed by OpenAI Codex, independent scope reviewer, 30 November 2026. Issue 149, Wilson–Majorana B08.3. On a torus with $N$ sites per axis, write $\beta=4\log N$ for the original stiffness. At the running test mass $m=-12/(25\beta)$, a massless fine kinetic floor $g$ suffices for the second-lift threshold $1/72$ precisely when $g>1/215+12/(25\beta)$ in the comparison $3(g+m)/(1+g+m)$ with $g+m>0$. [Schur comparison](neumann_second_lift.md)

**Cover and time direction.** Tile the spatial torus with cubes of side $s\mid N$. Keep all temporal bonds and extend each cube at the same spatial position through all times. In diagonal offset $j=0,\ldots,s-1$ the cube origins are $(j,j,j)$ modulo $s$. A positive bond in spatial direction $\mu$ is omitted precisely when its tail coordinate minus $j$ is $s-1$ modulo $s$. It therefore occurs in $s-1$ tilings, including wrapped bonds. Every temporal bond occurs in all $s$. The original kinetic energy is exactly the arithmetic mean of the tiling energies with each retained spatial square multiplied by $s/(s-1)$ and each temporal square kept at its original weight. In one unshifted packing, dropping the crossing spatial squares gives a lower bound with spatial multiplier one.

In one column let $f_t$ be the norm of its entire spin-colour slice at time $t$. The temporal transport between these slices is unitary, so its squared difference is at least $(f_{t+1}-f_t)^2$, including at the antiperiodic seam. The comparison operator on $f$ is the periodic time half-Laplacian with diagonal potential equal to the certified internal spatial floor at that slice, times the specified spatial multiplier. Taking the minimum over spatial columns gives a lower bound for that tiling. Averaging the $s$ tiling bounds gives a floor for the full four-dimensional operator. This proof remains valid for arbitrary temporal links. [Finite spatial and temporal calculation](../physical_period/neumann_boxes.cpp)

**Integer replay.** The grid unit in the recorded potential $v_t$ is $2^{-20}$. Each nonnegative spatial bound supplied by the outward-rounded residual is multiplied by $2^{20}$ and truncated downward. The diagonal mode next multiplies by $s$ and divides by $s-1$ with integer truncation. The positive integer witness $w_t$ may be produced by any iteration. For the cycle operator $A$ in integer units and $z_t=f_t/w_t$,
$$
 \langle f,Af\rangle-
 \sum_{\substack{t\\\mathrm{time\ slices}}}\frac{(Aw)_t}{w_t}|f_t|^2
 =2^{19}\sum_{\substack{t\\\mathrm{time\ bonds}}}
 w_tw_{t+1}|z_{t+1}-z_t|^2.
$$
Thus the integer floor is the maximum of $\min_t v_t$ and the rounded-down minimum of $2^{20}+v_t-2^{19}(w_{t-1}+w_{t+1})/w_t$. The numerator with the implementation's doubled denominator is at most $2^{48}$ because $1\le w_t\le2^{27}$, and adding the denominator minus one fits in signed 64-bit arithmetic. Finite scalar iteration only proposes $w$. I also independently eliminated the cyclic matrix at half a grid unit below each reported floor and verified all its pivots are positive. The archived column is the weakest selected by the worker after it checked every column. The archive permits independent reconstruction of that column's certificate. Recomputing the minimizing column from the field requires rerunning the worker. [Original replay](../physical_period/replay_neumann_tubes.py) · [Independent exact replay](check_neumann_temporal_tubes.py)

For the strict binary64 fixture build at $N=6,s=2$, flat links gave floor zero in both methods. The homogeneous noncommuting Hurwitz fixture gave $262143/2^{20}$ unshifted and $524286/2^{20}$ in both diagonal offsets. At $N=108$ the volume is $136048896$. Every site index and the largest unshifted column record index $5038847$ fit signed 32-bit arithmetic. Even the full local colour box at $s=6$ uses at most $648\cdot111$ lower-band slots. On the Linux worker the four binary64 quaternions and eight 32-bit neighbors take $160N^4=21767823360$ bytes. The $s=3$ floor and shift arrays add $60466176$ bytes. The two parity vectors together can occupy $2^{30}$ bytes of allocated capacity with the libstdc++ doubling rule, and a reallocation can temporarily retain another $2^{28}$ bytes. The actual batches reserved $32\cdot900$ MiB per worker. These are array counts and a scheduler reservation. [Original lattice layout](../wilson_lattice.hpp)

**Cutoff-independent spatial perturbation.** Let $g\le3$ be a certified massless fine floor valid at every temporal assignment. Change each adjoint spatial rotation by operator norm at most $r\le2$, comparing at the same temporal links. For a unit fine spinor, stack its tail values on all three positive spatial directions and divide by $\sqrt3$. The correspondingly normalized stack of transported head values also has norm one. If $\theta$ is their angle in the underlying real Hilbert space, the spatial kinetic energy is $3(1-\cos\theta)$. The head stack moves by chord at most $r$, hence by angle at most $2\arcsin(r/2)$. Write $a$ for the original spatial energy. Its new lower comparison is $3(1-\cos[(\arccos(1-a/3)-2\arcsin(r/2))_+])$, where the positive part takes the larger of its argument and zero. This function is increasing on $[0,6]$ and has slope at most one on $[0,3]$. Consequently the unchanged temporal energy, at least $(g-a)_+$, gives the perturbed total floor
$$
 \left(\sqrt g\sqrt{1-r^2/4}-\tfrac r2\sqrt{6-g}\right)_+^2 .
$$
For a target massless floor $k<g$, the admissible strict radius is
$$
 r<2\sin\!\left(\arcsin\sqrt{g/6}-\arcsin\sqrt{k/6}\right).
$$
Equivalently the two rational tests are $g-k-3r^2/2>0$ and $(g-k-3r^2/2)^2>r^2 k(6-g)$. The estimates compare complete gradient energies after restoring the counted spatial edges. They introduce no factor depending on the number of tilings, the lattice side, or the chosen temporal links. Gauge covariance permits a change of spatial gauge frame before measuring the radius. Fundamental center flips have zero adjoint cost.

In particular the previous exact Hurwitz spatial floor is $g=1$ at every admitted period. On its full spatial rotation neighborhood of radius $r=2/3$, the massless floor is at least $(13-4\sqrt{10})/9>1/26$, since $329^2-10\cdot104^2=81$. For $N\ge36$, the positive logarithm series gives $\log N\ge\log36>71/20$, hence $1/215+12/(25\beta)<1/26$. The second lift on this whole neighborhood exceeds $1/72$ at the running test mass, for every temporal assignment and every outgoing intermediate configuration. The same lower bound survives positive conditional averaging. [Exact extended Hurwitz field](neumann_second_lift.md) · [Rational threshold and perturbation tests](check_neumann_temporal_tubes.py)

**Recorded configurations.** For the unshifted 48-sweep fields, the sufficient comparison crosses the running-mass threshold at $N=45$ and $54$ for both starts. The retained adjoint radii at those periods are respectively $5732/10^6$ and $11162/10^6$ (cold and hot) and $18905/10^6$ and $24068/10^6$ (cold and hot). The other ten unshifted floors fall below the sufficient threshold.

The 14 unshifted jobs covered 202,716 columns and stored 972 time rows. The 14 diagonal jobs covered 402,408 columns across 62 tilings and stored 4,212 time rows. In the table $c_*$ is the comparison endpoint $4\log N\,(g-1/215)$ for a mass $-c/\beta$. For each start the integer is the floor of $10^5 c_*$, verified with a two-sided rational logarithm enclosure. The radius entries are guaranteed adjoint rotation perturbations in millionths at $c=12/25$.

| $N$ | Diagonal cube side | $10^5 c_*$ rounded down, cold / hot | Certified radius, cold / hot |
|---:|---:|---:|---:|
| 36 | 4 | 68263 / 71362 | 27330 / 31167 |
| 45 | 5 | 78706 / 83133 | 38657 / 43616 |
| 54 | 6 | 84682 / 91541 | 44164 / 51371 |
| 72 | 4 | 65590 / 69967 | 21695 / 26677 |
| 81 | 3 | 45776 / 47628 | Neither floor reaches the target |
| 90 | 5 | 75680 / 81853 | 32047 / 38437 |
| 108 | 4 | 63914 / 68598 | 18757 / 23878 |

The twelve passing fields admit the common radius $3/160$. Both recorded period-81 comparisons are strictly below $12/25$. An actual period-81 eigenvalue may exceed the comparison. These are deterministic field certificates for the stated bare test mass. Their equilibrium mass and an integrated signed Ward margin require separate estimates. [Unshifted records](../physical_period/neumann_tubes.xz)
