# Negative mass on all cells of the saved Wilson field

Issue 149, Wilson–Majorana B08, October recovery issue 112. Li Botao, human operator. OpenAI Codex calculation on 5fa9c151c661ca413c816a2f6d820f2992510ed6. The saved $36^4$ field is the normalized binary64 quaternion field of seed 30003601, hot start, 48 sweeps and 32 fixed streams, with SHA-256 6accf78f11fd4186aa4b76fc030b407fb23ba8e73fd41f020b4dd7203a5e5b29. The scheme uses the original thermal spin structure and centered side-three fermion averages. [Field generation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/hot36_projected_orbit.md)

On the $9^4$ fine cell with center $(9,9,9,9)$, at $m=-1/2592$ and noise stiffness $z=91/25$, the least eigenvalue of the Neumann Schur matrix with the exact outgoing October mean is strictly between $443559/10^6$ and $459644/10^6$. The integer residual, the floor for the fine inverse and the all-tag upper Rayleigh bound are independent of the Monte Carlo calculation. The separate sample of 64 shared site frames gave $0.44778922210412$. The upper enclosure is for the specified Neumann cell. [Exact fractions](hot36_integer_schur.json) · [Proof of the integer bounds](hot36_integer_review.md) · [Site-frame draws](hot36_patch_64.json) · [Path and noise checks](hot36_patch_readout_review.md)

## The whole field

For each of the 256 centered nine-cells, retain the spatial $3^3$ boxes on its nine time slices. On each $9\times3^3$ column the temporal covariant bond differences dominate the scalar differences of the nine slice norms. The resulting scalar tridiagonal has half the number of internal time neighbors on its diagonal, plus the certified slice potential, and off-diagonal $-1/2$. Exact leading minors on all 6,912 open columns give $W_C\succeq(3165/131072)I$ for the fine Wilson half-Laplacian $W_C$ on every nine-cell. This bound admits arbitrary temporal links. [62,208 spatial floors](hot36_spatial_floors.xz) · [All 256 cell bounds](hot36_column_certificate.json) · [Distinct replay](hot36_column_review.md)

Restoring the temporal links inside each centered $3^4$ fine box gives a stronger test. There are $12^4=20736$ disjoint boxes. The fine quadratic form includes half the squared covariant difference on each internal bond. Deleting all other bonds decreases the form. For each forward adjoint transport $R$ the lower off-diagonal block is $-R^T/2$, with $I/2$ added at both ends. The largest lower band displacement for three colors is $3\cdot27+2=83$. Every wrapped open box admits a site spin frame removing its internal thermal seam. A proposed lower Cholesky factor $B$ at shift $s$ proves the floor $s-\|W_C-sI-BB^T\|_\infty$ by the row-sum bound for a real symmetric matrix. Here the subscript $C$ denotes the internal box under test. Every residual entry is enclosed outwards. In units of $2^{-20}$ the resulting lower endpoints and multiplicities are

| Lower endpoint | 45055 | 49151 | 53247 | 57343 | 61439 | 65535 |
|---|---:|---:|---:|---:|---:|---:|
| Boxes | 18 | 150 | 1042 | 3131 | 5076 | 11319 |

Thus on every nine-cell and on the full field $W\succeq (45055/1048576)I$. Each three-cell may be replaced independently by any one of the certified cells, in its own gauge and spin frame. Intercell links and all later gauge fields are arbitrary. This statement holds on every compatible tiling. [Four-dimensional verifier](hot36_four_boxes.cpp) · [20,736 lower endpoints](hot36_four_floors.xz)

An integer factorization on the 18 weakest boxes sharpens this to $W\succ(22873/524288)I$ on the entire field. The other 20,718 boxes already exceed this value. In the 18 rechecked matrices the largest integer residual row sum including the entry enclosure is $10739974498<2^{34}$. If every internal adjoint rotation moves in operator norm by at most $r$, the stacked vector of its internal covariant forward differences moves by at most $2r\|x\|$ on any spinor $x$, since a site is the head of at most four internal bonds. The perturbed kinetic floor is at least $(\sqrt{22873/524288}-\sqrt2\,r)^2$ for $0\le r\le1/120$. At the running negative mass and $r=1/120$, the fine floor exceeds $1/191$, which gives a second-lift floor above $1/64$ even after these independent perturbations. [Integer replay](check_hot36_four_weak.py) · [Rational margin calculation](hot36_column_review.md)

Let $h=45055/1048576+m>0$. The first fine operator has $\operatorname{Re}D_W(m)\succeq hI$. For an original block $Q$ of norm at most one and intermediate field $y$, the joint form at any input $x$ satisfies
$$
 h\|x\|^2+\|Qx-\sqrt3\,y\|^2\ \ge\ \frac{3h}{1+h}\|y\|^2 .
$$
Substitute the actual fine Schur solution. The real part of the first effective Dirac matrix and the second lift (which adds a positive Gram) therefore exceed or equal $3h/(1+h)$. At $m=-1/2592$ this is $10850061/88551343$. At the running mass $m=-12/(25\beta)$ with $\beta=4\log N$, $N\ge36$, the inequality $\log36>7/2$ gives $h>1593169/183500800$ and
$$
 \operatorname{Re}L_2\succ \frac{4779507}{185093969}I\succ I/64 .
$$
Both statements hold for every outgoing history, and hence for the actual October conditional mean. Induction gives the effective Dirac floor $2\cdot3^jh/[2+(3^j-1)h]$ at each available depth $j$. The saved side 36 admits the two reductions $36\to12\to4$. Accretivity and continuity from positive mass preserve the original oriented fine Pfaffian throughout the interval. The conditional tube refinement and its perturbation radius are in the [independent review](hot36_column_review.md). The probability of this spliced family under the unrestricted physical law and the integrated Ward signs require separate estimates.

## Replay

Set **inc** to the physical_period directory containing the [pinned interval headers](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period). Supply the original link file under the name hot36.links. Check its SHA-256 against the value above before a replay. Run in the directory of this note with GCC 15.

~~~sh
g++-15 -std=c++17 -O2 -fopenmp -fno-fast-math -ffp-contract=off -frounding-math -I"$inc" hot36_four_boxes.cpp -o four_boxes
OMP_NUM_THREADS=4 ./four_boxes hot36.links > four.txt
xz -dc hot36_four_floors.xz | cmp - four.txt
python3 -B check_hot36_four_weak.py hot36.links four.txt
g++-15 -std=c++17 -O2 -fopenmp -fno-fast-math -ffp-contract=off -frounding-math -I"$inc" hot36_spatial_floors.cpp -o spatial_boxes
OMP_NUM_THREADS=4 ./spatial_boxes hot36.links > spatial.txt
xz -dc hot36_spatial_floors.xz | cmp - spatial.txt
python3 -I -B hot36_column_certificate.py spatial.txt | cmp - hot36_column_certificate.json
~~~
