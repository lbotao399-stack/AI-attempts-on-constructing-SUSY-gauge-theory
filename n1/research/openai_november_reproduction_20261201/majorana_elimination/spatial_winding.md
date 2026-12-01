# All eight spatial spin boundaries give the Majorana sources on the doubled spatial torus

Fix the original $SU(2)$ gauge links on an $N^4$ torus and repeat them on a $(2N)^3\times N$ cover with periodic spatial boundary and antiperiodicity in time. Label the eight sheets by $w\in\{0,1\}^3$. Label spatial spin boundaries by $s\in\{0,1\}^3$, with bit one for antiperiodicity. Use the same coordinate seam in every spatial block, with the sheets numbered from its wrap. The temporal-only SYM seam has $s=0$ and the QCD seam has $s=(1,1,1)$.

For a base spinor $v$ in spin sector $s$, put $(J_sv)(x+Nw)=(-1)^{s\cdot w}v(x)/\sqrt8$, where $x$ is the base site and the spatial sheet displacement leaves its time coordinate fixed. Character orthogonality makes the eight maps isometric with mutually orthogonal ranges exhausting the cover. Moving one link across a wrap multiplies the character by that sector's seam sign. Thus the cover Wilson operator restricts on each range to $J_sD_sJ_s^\dagger$, where $D_s$ is the original Wilson matrix with those spin boundaries. This also holds on any periodic choice of eliminated sites, including the [punctured cells](coordinate_decimation.md).

Let $I_w$ extend a base source by zero into sheet $w$. Whenever all eight inverses exist, the exact propagator between two chosen sheets is
$$
 I_w^\dagger\widetilde D^{-1} I_0
 =\tfrac18\sum_{s\in\{0,1\}^3\;\mathrm{spin\ boundaries}}(-1)^{s\cdot w}D_s^{-1}.
$$
It follows by using $J_s^\dagger I_w=(-1)^{s\cdot w}I/\sqrt8$. The result applies entrywise to the fixed-source clover contractions by linearity. It requires no convergence of a hopping expansion at negative mass.

**Zeros and marks.** The real orthogonal change of sheet coordinates commutes with the spin charge matrix $C$. In the oriented ratio $P_s=\operatorname{Pf}(CD_s)/\operatorname{Pf}(C)$ the determinants of this change of coordinates cancel. The cover ratio is exactly $\prod_sP_s$. Independent external Grassmann sources transform by the same orthogonal matrix in their linear couplings, so the complete source-generating polynomial factors into the eight sector generating polynomials at the transformed sources. This is the paired-orientation, arbitrary-insertion calculation of the [November transfer](partial_integration.md) on a direct sum. In particular, with both external spin-charge factors restored in the same order on both sides, the two-mark identity is
$$
 \left(\prod_sP_s\right) I_w^\dagger(C\widetilde D)^{-1}I_0
 =\tfrac18\sum_{s\in\{0,1\}^3\;\mathrm{spin\ boundaries}}(-1)^{s\cdot w}
       \big[P_s(CD_s)^{-1}\big]\prod_{s'\ne s}P_{s'}.
$$
At a kernel each bracket denotes its undivided complementary Pfaffian matrix, oriented by the charge denominator. This extension follows by polynomial continuation from large mass for the same fixed links. The left side at a kernel is likewise the single cover complementary coefficient. No division by a zero ratio enters the identity.

**Nontrivial sheet components of the eliminated vacuum.** Suppose $3\mid N$, eliminate $E$, the complement of sites divisible by three, and take $m\ge-1/24$. Denote the positive eliminated factors by $F_{E,s}$ and let $\delta=m+\lambda_3$, using the scalar gap in the [elimination proof](coordinate_decimation.md). It applies also on the rectangular cover since its period-three positive eigenvector lifts. For $w\ne0$ let $k$ be its number of nonzero bits and $r=kN$. At the two copies of a base site $x$ the distance on the unpunctured cover is $r$; punctures can only increase the intrinsic distance. The principal logarithm commutes with the orthogonal character decomposition. Consequently
$$
 \tfrac18\sum_{s\in\{0,1\}^3\;\mathrm{spin\ boundaries}}(-1)^{s\cdot w}\log F_{E,s}
 =\tfrac12\sum_{x\in E\;\mathrm{sites}}\operatorname{tr}_{\rm spin,color}
            (\log\widetilde D_{EE})_{x+Nw,x}.
$$
In the logarithm integral the scalar identity term vanishes between distinct sheets. For resolvent parameter $t\ge0$, conjugate by the exponential of the sum of the axial distances in the $k$ changed coordinates, with exponent $\log(1+(\delta+t)/(2k))$. This function attains distance $r$ between the two copies. Each of the $k$ directional Wilson shifts costs at most $(\delta+t)/(2k)$; the complementary spin projectors account for both directions. The resolvent block is bounded by $2(1+(\delta+t)/(2k))^{-r}/(\delta+t)$. Replace the denominator by $\delta$, integrate the power exactly, and take the half trace. This gives
$$
 \left|\tfrac18\sum_{s\in\{0,1\}^3\;\mathrm{spin\ boundaries}}(-1)^{s\cdot w}\log F_{E,s}\right|
 \le \frac{24k|E|}{\delta(r-1)}
          \left(1+\frac{\delta}{2k}\right)^{1-r}.
$$
All seven nonconstant spin components therefore vanish uniformly over the original compact gauge histories as $N$ tends to infinity through multiples of three, because $\delta\ge1/3720$. The retained Pfaffian and propagation through the retained coordinates can still carry spin dependence. The cover uses repeated links; no independent gauge-field measure on the larger torus has entered.

**Cluster readout.** For the $36^4$ cold-start, origin-zero field of the [matched-seam comparison](cluster_seams.md), the other six spatial spin profiles were run with the same seed, 32 threads and common mass enclosures. Bit zero of the worker mask is the temporal sign; its upper three bits give $s$. Both the solver and interval residual use the chosen mask on wrapping edges. The two patched files have SHA-256 `eba99d41f47e65143913ef45fc5fef68ed57f62894e27604c9f4e2bccaf596db` (solver) and `3b5282653d532a513063d628b8cf5061123e42f6afdf54a686fc3e8b53b34bfa` (certifier). Each real sheet-to-sheet clover interval was formed by the signed sum divided by eight, reversing both endpoints for a negative coefficient. Across both masses, the three lags, two spins and four source–sink choices, all $7\cdot48=336$ nontrivial sheet intervals exclude zero with absolute lower bound $2^{-34}$. These are finite conditional source contractions on one field. [Additional six spin profiles](spatial_masks36.json.xz) · [Exact dyadic transform](check_winding.py)

The transfer reviewer independently checked the orientation, the logarithm integral and two finite-field fixtures, including a singular spin sector. The normalized propagator formula requires all eight sector inverses; the complementary-Pfaffian formula extends to kernels.

**Six complete histories.** All eight spatial spin sectors are now available at temporal origin zero on each of the six matched gauge fields. The two mass enclosures are those for $\pm3/(25\log N)$. For each row below, the seven nonzero sheet displacements and 48 readings give 336 real intervals. The lower bound in the last column holds for every interval's absolute value.

| Side | Start | Positive | Negative | Strict lower bound |
|---:|---|---:|---:|---:|
| 36 | cold | 152 | 184 | $2^{-34}$ |
| 36 | hot | 199 | 137 | $2^{-35}$ |
| 45 | cold | 193 | 143 | $2^{-37}$ |
| 45 | hot | 204 | 132 | $2^{-38}$ |
| 48 | cold | 173 | 163 | $2^{-35}$ |
| 48 | hot | 181 | 155 | $2^{-35}$ |

Thus all $2016$ nontrivial real sheet intervals exclude zero. The recombined archive retrieved from the cluster had SHA-256 `ef5699a63404a86a7cfe881cb08a3b780e489f6e1d0c31f1f4d9d48f66e191e1`; the first history agrees entry for entry with the earlier archive. The joint thermal gauge integral and its Ward endpoint signs remain unevaluated by these fixed-field tests. [Other five histories](spatial_masks_additional.json.xz) · [Exact interval replay](check_winding.py)

**Two time origins and zeros in the Ward fit.** At the same six fields, translate the periodic gauge field so the source time is successively 0 and 1, retaining its original fermion seam. Average each real source row at those two origins with weight $1/2$. For the seven nonidentity sheets, the 2016 averaged contractions have 1126 positive enclosures, 889 negative enclosures and one enclosure containing zero. Individual origins give opposite signs in 718 cases. The unresolved reading is the cold $45^4$ field, displacement $(1,1,1)$, positive mass, negative spin, two magnetic clovers at lag $N/3-1$. Its exact enclosure is
$$
 \frac{[-201481201451277,\ 52149981548073]}{77371252455336267181195264}.
$$

In each spin sector, reconstruct the two spin traces of each of the three [Ward columns](retained_ward_derivatives.md) from the clover blocks and intersect with the worker's direct enclosures. Form the two determinants **after** averaging their columns in time. All $6\cdot8\cdot2\cdot2=192$ resulting endpoint signs resolve. The following are the complete sign reversals between $-3/(25\log N)$ and $3/(25\log N)$. Each entry gives $(N,\text{start},\text{mask})$, with bit zero denoting the antiperiodic time seam.

| Two-origin determinant on one gauge history | Opposite endpoint signs |
|---|---|
| Numerator $\det(\tau,s)$ | $(36,\mathrm{cold},13)$, $(45,\mathrm{hot},1)$, $(48,\mathrm{cold},9)$ |
| Denominator $\det(c,\tau)$ | $(36,\mathrm{cold},11)$, $(36,\mathrm{cold},13)$, $(45,\mathrm{cold},1)$, $(45,\mathrm{cold},3)$, $(48,\mathrm{hot},1)$, $(48,\mathrm{hot},15)$ |

The certified spatial Neumann lower bound is independent of bare mass and exceeds its maximum absolute value on this interval. A spin seam can be removed inside each contractible Neumann box by a site sign, and the temporal Wilson half-Laplacian is nonnegative. Thus the original Wilson matrix has strictly positive Hermitian part throughout the interval on these histories. The two determinants are continuous in mass. Each listed reversal forces an interior zero of that fixed-field determinant. In particular the thermal denominator (mask 1) has an interior zero on two backgrounds. A common fixed-field denominator lower bound on this interval fails already for the two sampled origins. The physical B08 fit uses the signed gauge averages of the columns and the complete prescribed time reading. Its denominator is open. OpenAI Codex's transfer reviewer independently reconstructed the traces from the worker and checked all 192 signs against the direct rows. [Original signed fit](retained_ward_derivatives.md) · [Two-origin records](winding_origin1.json.xz) · [Exact interval replay](check_winding_origins.py)
