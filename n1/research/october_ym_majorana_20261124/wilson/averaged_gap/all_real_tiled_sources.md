# The signed source hierarchy on the tiled restriction at every real mass

Use the [tile restriction](reflection_positive_ward_cut.md) on the original thermal Wilson–Majorana torus of side $N=M3^j$, with fixed even $M$, volume $V=N^4$, physical stiffness $\beta=4\log N/K$, $K>0$, and $A_N\to\infty$ with $A_N/\beta\to0$. Integrate the original oriented Grassmann polynomial at bare mass $m$. Divide each full or restricted expectation by its own vacuum. At all sufficiently large $j$ both vacua are strictly positive for every real $m$. Every temporal bond cut between tiled layers gives a positive semidefinite reflection Gram form throughout this mass range.

For a coefficient of $2k$ source rows, $0\le k\le6V$, the change in the signed normalized expectation is at most
$$
 (1+|m|)^{-k} e^{-VA_N/83}.
$$
This holds uniformly over all orthonormal source frames and all multiplying gauge observables of modulus at most one. It holds also after any finite sequence of the published October gauge kernels, with any measurement of modulus at most one on the retained gauge history. The same bound holds for the **sum** of the absolute errors over the standard coordinate coefficients of every order, after multiplying each error by its indicated $(1+|m|)^k$. Each coordinate may use a different bounded observable. The input fermion is the original fine Majorana field.

**Mass and bond reflection.** In the original canonical coherent variables $\psi,\bar\psi$, the mixed block of the spatial action is $\bar\psi B_m\psi$ with $B_m=B_0+mI$. Both pairing blocks and the temporal overlap are mass independent. Thus the factor changing the weight from zero mass to real $m$ on the positive half is the even Grassmann polynomial
$$
 \exp\left(-m\sum_{\substack{x\text{ in the positive half}\\\mathrm{sites}}}\bar\psi(x)\psi(x)\right).
$$
The color and coherent-mode evaluation in $\bar\psi(x)\psi(x)$ is the canonical one. The physical antilinear reflection sends each column to the transpose row and each row to the transpose column at the reflected site. Its reversal of Grassmann order sends their ordered product back to the row times the column. The two copies of a possible seam sign multiply to one. This is precisely the canonical mass term $m\lambda^T C\lambda/2$ in the action, with the original charge matrix $C$ and Majorana field $\lambda$. Both opposing cuts are bond midplanes. Each site occurs exactly once in the product of the positive-half exponential and its graded reflection. Multiplying a positive-half insertion by this exponential and by the positive-half tile indicator $G$ therefore gives the restricted unnormalized reflection pairing at $m$ from the full one at zero. The latter is positive semidefinite on even gauge-invariant half insertions. [Coherent variables, reflection and order reversal, equations (4)–(10)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md) · [Canonical mass block](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)

**A uniform denominator.** Let $Z_m$ and $Z_{\rm g}$ be the original thermal and pure Wilson partitions. For $T_m,T_{\rm g}$ the corresponding physical transfers in the same scalar gauge normalization, the fully occupied isometry $J$ gives $J^*T_mJ=T_{\rm g}$. The equality extends across the singular spatial blocks by polynomial continuation in the canonical mass. The real $T_m$ is self-adjoint and $N$ is even. For $\|\cdot\|_N$ the Schatten norm of order $N$,
$$
 Z_m=\|T_m\|_N^N\ge\|J^*T_mJ\|_N^N=Z_{\rm g}.
$$
There is no hopping Jacobian left in this comparison. [Canonical compression and normalization](../../october/wilson_majorana_transfer_compression.md)

The original Wilson operator $D_W(0)$ has norm at most $12$ by its diagonal and eight projected unitary hops. For $|m|\ge24$, every singular value of $D_W(m)$ is at least $|m|-12$. The real oriented Pfaffian has leading term $m^{6V}$ with coefficient one. It cannot vanish on either of these two real rays at any field, and $6V$ is even. It is therefore positive there and at least $(|m|-12)^{6V}$. Together with the compression this gives
$$
 \frac{(|m|+12)^{6V}}{Z_m/Z_{\rm g}}
 \le
 \begin{cases}
 36^{6V},& |m|\le24,\\
 3^{6V},& |m|\ge24 .
 \end{cases}
$$

**Removal of the failed tiles.** In a spin-color frame with $2k$ selected rows, the undivided coefficient is, up to a unit phase, the Pfaffian of the complementary $(12V-2k)$-dimensional skew compression. This follows by a unitary completion of the rows in the Berezin integral, including the determinant of the change of variables. The charge matrix is unitary. The absolute coefficient is at most $(|m|+12)^{6V-k}$, also for gauge-dependent orthonormal frames. After multiplication by $(1+|m|)^k$ and division by $Z_m/Z_{\rm g}$, its absolute value is bounded by $36^{6V}$ against the pure Wilson probability. This includes the vacuum at $k=0$.

The omitted pure probability is at most $e^{-VA_N/82}$. In particular
$$
 \left|1-\frac{Z_m^{\rm cut}}{Z_m}\right|\le36^{6V}e^{-VA_N/82}<\tfrac12
$$
eventually, simultaneously for all real $m$. Removing the failed set from a source measure with the original denominator costs at most $36^{6V}e^{-VA_N/82}$ in weighted total variation. Changing the retained measure to its own normalization costs at most $2\cdot36^{12V}e^{-VA_N/82}$. There are at most $2^{12V}$ standard exterior coordinate coefficients, including the vacuum. The sum of the two costs times this count is at most $e^{-VA_N/83}$ eventually since $A_N\to\infty$. The same single-frame estimate applies in every orthonormal frame. Odd source orders vanish by Grassmann parity.

An October gauge step is a positive kernel of total row mass one. Integrating a terminal test of modulus at most one conditionally against any finite composition gives a fine-field test of modulus at most one. This also holds for a test of the full retained gauge history by successive conditional integration. The preceding total-variation comparison therefore passes to every such history without any change in its error. [Recovered kernel integrability and signed norm bound](../../october/OctoberPushVariation.lean)

**Fine and coarse fermions in the same expectation.** At each October gauge step use the original normalized odd-ratio fermion transform and integrate all its variables, including the last fermion. Its unit Berezin integral at fixed parent field implies that the undivided joint vacuum is still $Z_m$; the same holds with the tile indicator. For $L_t$ the product of the first $t$ fine-to-coarse ratios $\ell_i\ge3$, the linear mean at level $t$ is $L_t^{-1/2}Q_{L_t}$ applied to the fine fermion, where $Q_{L_t}$ is the product of the prescribed block averages and has norm at most one. Level zero has $L_0=1$. The squared norm into the direct sum of all levels is at most $\sum_{t\ge0\,;\,\mathrm{levels}}3^{-t}=3/2$. On the coarse direct sum the one-step shift of independent innovations has norm at most $1/\sqrt3$ and their individual charge-stripped contacts have norm at most $1/3$. The inverse of identity minus that shift is its finite geometric series. Restoring the unitary site charge thus bounds the full fluctuation contact by $b=1/[3(1-1/\sqrt3)^2]$. Its fine rows and columns vanish. [Normalized one-step composition and unrestricted contacts](october_retained_history_sources.md)

For $2q$ orthonormal rows on the joint field, select the $2k$ supplied by the fine mean. Their exterior norm is at most $(3/2)^k$. The remaining oriented Gaussian Pfaffian is bounded by $b^{q-k}$ by the determinant square. The normalized integrated absolute cost at a fixed gauge history, measured against pure gauge probability and its Markov extension, is bounded by
$$
 36^{6V}
 \sum_{\substack{0\le k\le\min(q,6V)\\\mathrm{fine\ source\ pairs}}}
 \binom{2q}{2k}b^{q-k}\left(\frac{3}{2(1+|m|)}\right)^k .
$$
A term is zero if any purely fine row was assigned to the fluctuation contact. For $h$ such rows each nonzero term therefore has $k\ge\lceil h/2\rceil$. The number of joint field components is at most $12V\sum_{t\ge0\,;\,\mathrm{levels}}81^{-t}=12V\cdot81/80$. Thus both the finite binomial sum after removing $(1+|m|)^{-\lceil h/2\rceil}$ and the number of coordinate coefficients cost at most $e^{CV}$ with an absolute $C$, uniformly in depth. Apply the same omission and vacuum comparison as above. Every joint coefficient changes by at most $(1+|m|)^{-\lceil h/2\rceil}e^{-VA_N/83}$; the weighted sum over the coordinate hierarchy has the same bound $e^{-VA_N/83}$. The source frames and the bounded gauge tests may depend on the full sampled gauge history. The surviving independent coarse contacts carry the original step precision.

**Actual October sides and stiffnesses.** Fix any published physical period indexed by $p$. At mesh $n$ let $N$ be the actual side in sites and $\beta$ the actual bare Wilson stiffness. The October construction gives $\beta/\log N\to11/(3\pi^2)$. Each side at an earlier mesh divides $N$, is a multiple of four, and increases strictly with the mesh. For prescribed $A_N\to\infty$ with $A_N/\beta\to0$, take the latest mesh at or below $n$ whose side is at most $(\beta/A_N)^{1/8}$. Every fixed earlier mesh eventually qualifies. The selected side tends to infinity, while its ratio to $N$ tends to zero. Choose that side as the number of tiles per axis. Their common width $L$ is the corresponding product of actual blocking ratios, and
$$
 L/N\to0,\qquad L\ge N(A_N/\beta)^{1/8},\qquad
 \beta L^4(A_N/\beta)^{1/2}\ge VA_N .
$$
The conditional pure probability of an internal price above $2L^4(A_N/\beta)^{1/2}$ is at most $\exp[-\beta L^4(A_N/\beta)^{1/2}]$ by the [tile estimate](all_mass_source_spectra.md), since its surface and logarithmic costs are eventually below $(A_N/\beta)^{1/2}$. There are at most $N^4$ tiles. The failure probability is at most $e^{-VA_N/2}$ eventually. The even number of layers supplies the opposite bond cut for every tile interface; every translated box of width $L$ has internal price per site at most $32(A_N/\beta)^{1/2}+24/L$. All the normalized comparisons above apply to every prefix on these actual sides, including ones with a growing number of levels. The source argument permits arbitrary lattice separations. An exact measurement at one third of the period requires $3\mid N$. The [Ward polynomial calculation on the actual meshes](funded_ward_times.md) permits every integer separation strictly inside a fixed range of physical fractions, including the integer part of one third and exact one quarter. [October divisibility and actual composed ratio](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Scale.lean#L28-L93) · [Recovered fixed-period running](../../october/PhysicalScale.lean)

The mesh selection, divergence, eventual size bound and divisibility by four were checked with Lean 4.32.0 against both the independent source build and the released library. [Lean proof](../../october/OctoberReflectionMesh.lean) · [Matching object hashes](../../october/reflection_mesh_replay.json)

The full Ward numerator and fitting denominator can still vanish inside the retained tiles. Estimating their signs on this restricted ensemble at the interacting mass is the remaining B08 problem.

[Independent AI scope review of the mass, source and calendar calculations](all_real_tiled_sources_review.md)
