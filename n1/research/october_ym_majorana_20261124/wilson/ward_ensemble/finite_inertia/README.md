# Two certified negative thermal Wilson Pfaffians

On the $6^4$ Wilson torus with periodic gauge links and temporally antiperiodic adjoint fermions, let $n_-$ be the negative inertia of the Hermitian even-site Schur matrix in the [original two-projection calculation](../README.md). The archived link field is the exact unit normalization of each stored integer quaternion. The last column is a lower bound on the distance of the Schur spectrum from zero at that field and mass.

| Warm-up seed | Bare mass | $n_-$ at both comparison matrices | Bare Pfaffian sign | Spectral gap bound |
|---:|---:|---:|---:|---:|
| 810019 | $-3/4$ | 3890 | $-1$ | $253318441/2^{40}$ |
| 810011 | $-7/8$ | 3886 | $-1$ | $62648813/2^{38}$ |

### Arithmetic certificate

For a nonzero integer quaternion $p$, the adjoint rotation of $p/|p|$ is rational, with denominator $|p|^2$. Round each ordered two-hop rotation entry to the nearest multiple of $2^{-25}$, ties away from zero. The eight immediate reverse paths vanish, leaving 56 terms with spin-projector product of norm at most one. The rational color rounding costs at most $3\,2^{-26}$ per path. The resulting dyadic matrix $\widehat H$ is checked Hermitian entrywise and obeys $\|H-\widehat H\|_2\le84\,2^{-25}$. The squared mass diagonal and the thermal seam are exact.

The comparison shift is $s=2^{-12}$. For each sign, Hermitian pivoting supplies a permutation, unit triangular $L$ and Hermitian block diagonal $D$ for $\widehat H\pm sI$. Round the factors to $2^{-40}$, count the signs of their one-dimensional pivots and evaluate every two-dimensional pivot determinant and trace over the rationals. The comparison matrix is the exact product $LDL^*$ in the permuted frame. Its inertia is that of $D$.

In the residual calculation let $n=7776$ and $M$ be the computed product of $L$ and the two-sparse pivot columns of $D$. Let $e$ be the largest measured lower-triangular entry residual for $ML^*$, measuring a complex entry by the sum of its absolute real and imaginary components. The direct binary64 inner products and nonnegative norm enclosures give a reconstruction error at most
$$
4ne+4\gamma_{16n+64}\|M\|_F\|L\|_F+4\gamma_{32}\|L\|_F^2\|D\|_F,
\qquad \gamma_j=\frac{j}{2^{53}-j}.
$$
Indeed a classical complex dot product comprises real products and additions, with each term passing through fewer than $16n+64$ roundings. For $LD$ the two pivot rows require fewer than 32. The complex absolute-component envelope costs at most $\sqrt2$ per factor relative to its Frobenius norm. Reflecting a triangular error to the omitted half costs at most another $\sqrt2$ in Frobenius norm. These factors are covered by four in each product term. The factor four in $4ne$ bounds rounding in subtraction and addition of absolute differences, followed by the Frobenius norm of the reflected residual. All nonzero partial products and sums are multiples of $2^{-120}$ or coarser. The checked dimensions and component bounds exclude overflow. The norm enclosures square upward-rounded integer components and sum in overflow-checked panels. The factorization itself supplies only the proposed factors. [Stencil](certify_stencil.py) · [Residual and pivot bounds](certify_inertia.py) · [Direct lower-triangle product](product_bound.c)

For each sign, subtract the reconstruction error rounded upward to a multiple of $2^{-40}$ and the stencil error from $s$. The smaller remainder across the two signs is the positive gap bound in the table. Indeed the lower product lies strictly below $H$ and the upper product strictly above it by that margin. Their matched inertia bounds the eigenvalues on either side of zero. The charge-normalized sign is $(-1)^{(n_--3888)/2}$.

The receipt also archives the regenerated binary64 inputs before rounding to the integer grid $2^{-27}$. Their norms are at least $7/16$. Normalizing two vectors a distance $d$ apart displaces them by at most $2d$ divided by the norm of the first vector. Here $d\le2^{-27}$. Each adjoint link changes by at most twice the normalized quaternion displacement. The 56-path estimate gives a Schur perturbation at most $1024\,2^{-27}$, below both margins. The pre-rounding inputs also have negative sign after exact unit normalization. The historic chain records contain the seeds and gauge observables, without hashes of the original floating fields. [CRC-checked inputs and factors' receipts](macos.rows.gz) · [Exact output](verified-fields.json)

### A mass interval of each orientation

Write $m_0$ for the sampled mass and $r=2^{-20}$ for the maximum link quaternion chord from one of the two exact fields. Each directional hopping sum is unitary on the full torus. Its forward and backward shifts act on complementary orthogonal spin projections, including the temporal seam. Both parity blocks of the full hopping operator thus have norm at most four. Each block changes by at most $8r$ since an adjoint link changes by at most $2r$. With $|m-m_0|\le2^{-16}$ the Schur change obeys
$$
\|H(U,m)-H(U_0,m_0)\|_2\le64r+[2(4+m_0)+2^{-16}]2^{-16}.
$$
The remaining gaps are respectively $77157417/2^{40}$ and $19657133/2^{38}$, both greater than $2^{-14}$. The ordered eigenvalues retain the two counts in the table throughout the corresponding boxes.

At site $x$ use all 24 based plaquettes, one for each coordinate plane and pair of direction signs. Write $R_P$ for the adjoint holonomy around the based plaquette $P$. For the exact field, the integer checker bounds the smallest eigenvalue of the following matrix at every site:
$$
\sum_{\substack{P\text{ based at }x\\24\text{ plaquettes}}}(I-R_P)^*(I-R_P)
\succ \begin{cases}
(69244041/2^{24}) I & (810019),\\
(31612707/2^{23}) I & (810011).
\end{cases}
$$
If $(w,v)$ are the scalar and vector parts of the integer plaquette product, its contribution is $4(|v|^2I-vv^T)/(w^2+|v|^2)$. Round entries down on the $2^{-24}$ grid and subtract three grid units from each diagonal, then verify strict positivity of all three leading principal minors after the displayed scalar shift. The rounding error of one symmetric three-by-three matrix has operator norm at most three grid units. [Integer checker](curvature_bound.py)

For any spinor, the squared holonomy difference on one face is bounded by four times the sum of its squared covariant edge differences. Each unoriented edge occurs 24 times over the based faces. The sum of all squared edge differences is twice the massless real Wilson form. Division by $4\cdot24\cdot2=192$ gives lower bounds $23081347/2^{30}$ and $10537569/2^{29}$ on the Hermitian part of the massless Dirac operator. The same estimate holds on every periodic cover of the respective link array, including a flat scalar twist of modulus one. These bounds still exceed $1/64$ after a perturbation of $8r$. Thus each $6^4$ field in the corresponding ball has positive Pfaffian at $m=-1/64$ by continuation from positive mass. At positive mass the inertia is 3888 by continuation to arbitrarily large mass. As the mass increases from $m_0+2^{-16}$ to $-1/64$, the signed net crossings, counted upwards in charge-paired eigenvalues of the Schur matrix, are $+1$ and $-1$, respectively. This brackets zeros of the individual field Pfaffians.

### Both sectors have positive measure

Write $\beta\ge0$ for the Wilson stiffness and $p_-$ for the negative-sign probability under the normalized bare absolute-Pfaffian Wilson law. Fix a spanning tree of the fine torus. Gauge-fixing the tree to the identity leaves $5184-1295=3889$ independent Haar bonds before Wilson and fermion weighting. This follows by integrating the tree links successively and applying left and right Haar invariance to the other links. In that frame choose every remaining bond within chord $r$ of the corresponding target bond. Comparison in the target gauge preserves the chord and every gauge-invariant observable. A unit-quaternion Haar ball has probability at least $8r^3/(3\pi^3)$ by integrating $2\sin^2\theta/\pi$ over $0\le\theta\le r$.

The sum of the 7776 plaquette prices increases by at most $4\cdot7776r$ on a target ball. The certified upper bounds on the central sums are $6451279575/2^{23}$ and $13029476759/2^{24}$. Write $W=770$ or $777$ for the corresponding ceiling throughout the ball. Every row of the full Wilson matrix has squared norm $(4+m)^2+4$, since the eight neighbors are distinct and each directional pair of spin projections sums to the identity. Hadamard's inequality bounds the absolute bare Pfaffian everywhere by $[(4+m)^2+4]^{3888}\le16^{3888}$. On the target ball it exceeds $(2^{-14})^{3888}$ by the Schur gap. Therefore throughout its stated mass interval,
$$
p_-\ge \left(\frac{8r^3}{3\pi^3}\right)^{3889}e^{-\beta W}\,2^{-18\cdot3888}.
$$
At the identity field the full Dirac singular gap is at least $1/2$ for these masses since the thermal temporal sine has magnitude at least $1/2$. The even block of its inverse equals $(4+m)H^{-1}\gamma_5$, so the Schur gap is at least $(4+m)/2$. On the identity ball it exceeds one after subtracting $64r$, the Pfaffian is positive and the Wilson price is below one. The same argument gives
$$
1-p_-\ge \left(\frac{8r^3}{3\pi^3}\right)^{3889}e^{-\beta}\,16^{-3888}.
$$

### The recovered October conditional law

For `StepData` of the published October gauge kernel, let $z=\beta\,\mathrm{penalty}\ge0$ and $B$ be the number of coarse bonds. Each tag has nonnegative likelihood, their sum is one, the link price lies in $[0,2]$, and each outgoing bond has the same positive Haar normalizer $Z$. At every fine field $U$ and coarse field $V$ the actual density obeys
$$
e^{-2zB} Z^{-B}\le \mathrm{density}(U,V)\le Z^{-B}.
$$
For the original bare sign event with probability $p_-$, write $p_-(V)$ for its conditional probability after this gauge step. Integrate the lower density bound against the negative sector and the upper bound against its positive complement. Interchange signs for the other inequality. This gives
$$
e^{-2zB}\,\frac{p_-}{1-p_-}\le \frac{p_-(V)}{1-p_-(V)}
\le e^{2zB}\,\frac{p_-}{1-p_-}.
$$
On the $6^4\to2^4$ ratio-three step, $B=64$. In a longer compatible history, subsequent nonnegative pushes preserve the cross-multiplied inequalities. For a final-field observation alone one can apply the same argument at *each* step: the integrated sector masses are conserved up to that step. The best factor uses the minimum of $2zB$ over that history. The marked event throughout is the orientation of the original bare fine operator. A joint blocked fermion matrix has its own sign. The finite probability bounds and mass intervals here do not locate the zero of the integrated physical Ward numerator.

[Published noise and tag definitions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean) · [Lean proof](OctoberSignSectors.lean) · [Independent-build and release-object comparison](october-sign-sectors-replay.json)

### Replay

From this directory run the following commands with NumPy and either SciPy or the original LP64 LAPACK. The first verifies the archived scalar arithmetic and recalculates every plaquette inequality. The second additionally proposes four new factorizations and runs the full residual enclosure on the archived integer link arrays. Different factor hashes can certify the same physical inertia.

~~~sh
PYTHONPATH=.. python3 -B read_certificate.py macos.rows.gz
PYTHONPATH=.. OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 python3 -B read_certificate.py macos.rows.gz --refactor
~~~

To compile the four Lean statements, run `lake env lean /absolute/path/to/OctoberSignSectors.lean` from the October submission pinned above with Lean 4.32.0. The matrix arithmetic and its physical interpretation are separate from these four Lean statements.

[Simple Pfaffian zero and the full point-source second moment](point_source_second_moment.md) · [Independent AI arithmetic review](completed_inertia_review.md) · [Independent AI geometry review](finite_sector_geometry_review.md)

The cluster independently regenerated both integer fields and repeated all four shifted factorizations. The integer-field SHA-256 hashes and the negative inertias 3890 and 3886 agree with the Mac. The binary64 input hashes differ. In the listed seed order the cluster's margins are $63329485/274877906944$ and $125308135/549755813888$. Run `PYTHONPATH=.. python3 -B read_certificate.py cluster.rows.gz` to verify its factor enclosures, plaquette bounds and both neighborhoods. [Cluster receipt](cluster.rows.gz) · [Physical Ward projections and endpoint reweighting](ward_residues/README.md)
