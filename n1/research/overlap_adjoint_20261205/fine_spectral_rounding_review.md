# Independent review of fine spectral rounding for all physical words

Issue #305, C14/C18, independent adjoint overlap, input main `0dc1e61d49774492b7f992d01f386402136871b4`. Li Botao (human operator), OpenAI Codex `/root/phase_review` (independent internal AI scope review). I checked [the rounding and positive-mass comparison](fine_spectral_rounding.md) at Git blob `6781452f35ef9ce7ef45ec3b5335db5b847dd03c`.

**Fine symmetries and zeros.** The original charge intertwines the transposes of both $D$ and $D^*=\mathrm{chir}\,D\,\mathrm{chir}$, since chirality intertwines its own transpose with that charge. Hence $|D|^2=(D+D^*)/2$ and every real spectral projection of $|D|^2$ obey the same intertwiner. The projection commutes with $D$ by normality, so the rounded product is charge compatible. It also preserves the original antiunitary and chiral Hermiticity. On each removed positive singular subspace the conjugate nonreal eigenvalues of $D$ are exchanged by chirality; the chirality trace there is zero. Setting that whole subspace to zero preserves the index and the circle identity $\operatorname{Re}D=D^*D$ for the rounded operator. Its Pfaffian is zero if any zero mode remains. Otherwise the positive-mass path to identity is strictly accretive at positive mass and has the prescribed real orientation; continuity gives nonnegativity at mass zero. For a rounded zero space of dimension $d$, at least $d$ of the fine mean rows must saturate it to read a nonzero word. Noise contacts consume rows and cannot reduce this requirement.

**Undivided comparison.** The rounded perturbation has norm at most $\tau$ by spectral calculus. The positive-mass perturbation has norm at most $m\|1-D\|\le\tau$. On the affine segment the sorted singular values are at most the corresponding original ones plus $\tau$ by the singular-value variational characterization. For $l$ fine row insertions the complementary Pfaffian bound, capped at $\eta=\beta^{-1/30}$, costs at most $\eta^{-l/2}(1+\tau/\eta)^{6V}p_\eta$. This is an undivided minor and is valid even when every matrix on the segment is singular. The infinitesimal skew quadratic insertion costs at most $(12V)^2\tau$ and two additional row slots.

For a noise subset of $l$ arbitrary unit rows at width $B$, factor its row matrix as a square matrix times an orthonormal row frame, discarding linearly dependent subsets whose Pfaffian vanishes. The square determinant has modulus equal to the exterior row volume, at most one by Hadamard's inequality. On the row frame the skew covariance has norm at most $(1-B^{-1})/2$, giving Pfaffian modulus at most $[(1-B^{-1})/2]^{l/2}$. The remaining mean rows have norm at most one by coisometry. This also covers $B=1$, where only the empty noise subset survives. At most $2^k$ choices give the common pointwise majorants in (3). Deterministic continuous dependence on the rows and finitely many levels and integer degrees justify putting the pointwise supremum inside the integral. No continuity in the links is needed for the sharp spectral cutoff.

**Growing degree and normalization.** Put $a=V\beta^{-1/80}$, so $\tau=e^{-a}$. For $k\le a/\log\beta$, the log cost $(k/2)\log(1/\eta)\le a/60$. The remaining positive costs from the derivative bound and the original capped-product pressure, divided by $a$, tend to zero:
$$
 [2\log(12V)+k\log2+\log(1/\eta)+6V\tau/\eta
     +CV\beta^{-1/40}]/a\ \longrightarrow\ 0 .
$$
This gives the unnormalized error in original vacuum units at most $e^{-3a/4}$, and the corresponding upper bound for the integral of the supremum of the deformed words is $e^{a/12}Z_0$. Write $Z'$ for the deformed vacuum; the empty word gives $|Z'/Z_0-1|\le\delta=e^{-3a/4}$ and hence $Z'>0$ eventually. The integrated supremum with each word divided by its **own** vacuum is bounded by
$$
 \delta+\frac{\delta}{1-\delta}e^{a/12}\le e^{-a/2}
$$
for sufficiently large $N$. This also bounds the signed-test discrepancy of the vacuum laws via their positive scalar densities. On a level with $R\le a/\log\beta$ coordinate rows, summing the normalized integrated absolute errors over all subsets costs at most
$$
 2^R e^{-a/2}\le\exp[-a/2+a\log2/\log\beta]\le e^{-a/3}
$$
eventually. Each coordinate word has degree at most $R$, so every summand is covered by the original supremum. I accept (1)–(3), the comparison of the probability laws, and the all-coordinate sum within these cutoff, degree and rank ranges. The estimate resolves singular values below the exponentially small threshold; the physical source normalization at larger singular values remains open.
