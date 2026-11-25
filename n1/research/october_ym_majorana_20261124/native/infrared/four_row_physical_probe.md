# Four physical source rows on the periodic massless native measure

OpenAI Codex, independent scoring researcher for Li Botao. Use either native action, its original positive periodic massless partition $Z_0$, and the twelve transported physical rows $F$ on a fixed physical ball in the [native source logarithm](finite_rank_probe_commuting_log.md). A positive probe at strength $t>0$ adds $tF^\dagger F$ in physical units. Write $Z(t,F)$ for its partition, including the complete source norm and saturated sectors. All limits in the first part fix the cutoff $N$ and physical period before $g\downarrow0$.

**Rank four loses one logarithm.** Let $L$ be any contraction from the twelve source coordinates to four, including gauge-dependent contractions. For compatible chiral and charge rows write $Z(t,LF)$ for their positive probe; for arbitrary rows the same upper bound holds for the integral of their full exterior Hilbert norm. For some positive constants depending on this fixed cutoff and row,
$$
 \sup_L\frac{Z(t,LF)}{Z_0}\le C_N g^{-3},\qquad
 c_Ng^{-3}\le\frac{\int_{S^2} Z(t,F_n)\,dn}{Z_0}\le C_N g^{-3}.
 \tag{1}
$$
Here $dn$ is probability area on the root color sphere, and $F_n$ is the four-spin row obtained by projecting its color onto the real unit vector $n$. This color average is gauge invariant. By contrast the full twelve-row ratio has strictly positive limit after multiplication by $g^3/\log(1/g)$. If all four projected outputs have the same chirality, their ratio tends to one.

To prove (1), denote the fine Haar partition without matter by $Z_{\rm pure}$. Global coercivity on the common admissible domain compares each native gauge action above and below with positive multiples of the fundamental Wilson energy. The Wilson pure center theorem, the positive action gap off admissibility and the native massless partition asymptotic therefore give
$$
 c_Ng^{9V-3}\log(1/g)\le Z_{\rm pure}\le C_Ng^{9V-3}\log(1/g),
 \qquad c_Ng^{9V}\le Z_0\le C_Ng^{9V},\qquad V=N^4.
$$
For the four-corner massless bounds compare its action to the original action with a constant rescaling of $g$ under the same positive massless weight. In a rooted tree frame let $r$ be the largest imaginary length of the four winding quaternions, and $w_e$ the remaining links relative to their reference seam. The Wilson pure estimates for $\mathbb E r$ and $\mathbb E|w_e-I|$, after the same upper and lower partition comparison, show that the native pure expectation of the bounded distance to the nearest central flat representative is at most $C_N/\log(1/g)$. [Pure center bounds](../../wilson/mass_root/thermal_center_limit.md) · [Both gauge comparisons](../../../../plaquette_rotations.md) · [Original massless denominator](../../../../weak_coupling_measure.md)

The full polynomial $P_F$ on a central field has only its twelve-source coefficient: all twelve flat constant spinors must be saturated and their images span the entire output. The norm of its coefficients of degree at most four is bounded on the admissible domain and Lipschitz near each central orbit at fixed $N$ by the bordered formula and the local smoothness of the row and reconstruction. It is consequently bounded by a fixed multiple of the bounded distance just estimated. Source projection acts by exterior powers of the contraction $L$; every power has norm at most one. Its output only uses these degrees. Multiplying the resulting pure expectation by $Z_{\rm pure}/Z_0$ proves the upper bound uniformly in $L$, including measurable choices. Smooth operator limits can also be used at the exact kernels since these are unnormalized coefficients.

For the lower bound use a compact neighborhood of a regular commuting flat field with one noncentral winding. Its periodic adjoint kernel consists of the four constant spinors of its parallel neutral color in a parallel frame. For $n$ with nonzero projection on that root color, $F_n$ maps its kernel isomorphically onto the four-spin output, with eigenvalue modulus $|\ell^{-2}\int f|$ times the absolute color projection. Its positive probe weight is strictly positive at that flat field. Continuity gives a strictly positive lower bound on a fixed neighborhood after averaging $n$. In the Wilson tree coordinates choose all four imaginary lengths in small fixed positive intervals below one, their first axis in a fixed patch, and the three remaining axes within angle $c g$ of it. Restrict all $3V-3$ independent displacements $w_e$ to balls of radius $c g$. The compact limiting regular flat family can be taken entirely in the positivity neighborhood. These constraints have Haar mass at least $c_N g^{6+9V-9}$. All commutator and displacement chords are $O_N(g)$, so the native action is at most $C_Ng^2$ by the two energy comparisons, and all these fields are admissible for small $g$. This gives the lower bound in (1).

For purely chiral rows the inverse has zero compression at every invertible field because the native massless Dirac operator exchanges chiralities. At a zero-charge kernel both chiralities occur, so these rows cannot saturate it. The positive probe weight therefore equals the original vacuum throughout charge zero. At this fixed cutoff the nonzero-charge set is separated from the compact set of flat fields. A sufficiently small neighborhood of it would otherwise contain a sequence with action tending to zero, converging to an admissible flat charge-zero field, contrary to local constancy of the index. Thus the nonzero-charge contribution of the bounded probe weight is $O_N(e^{-c_N/g^2})$. Dividing by $Z_0$ proves the claim.

**A necessary and sufficient finite-row criterion at physical coupling.** This part holds at every coupling and in particular on $g^2\log N=K$. Split the compatible physical output orthogonally into finitely many charge- and chirality-preserving blocks of at most four complex rows. This is possible by choosing quaternionic basis pairs within each chirality. Denote the resulting row maps by $F_1,\ldots,F_b$. Take $R_0=0$ and $R_j=t\sum_{i=1}^{j}F_i^\dagger F_i$. If a fixed decomposition uses a root color frame, it may be averaged over its gauge orbit as a single auxiliary frame with probability Haar at the beginning of the integral. The initial and final partitions are frame independent. Intermediate probabilities then live on the joint gauge and frame space.

Write $Z_j$ for the positive native partition of $D+R_j$, where $D$ is the reconstructed skew-adjoint physical Dirac operator, with the original scalar normalization. Under the probability proportional to its weight the operator $D+R_j$ is invertible: its kernel is precisely the common kernel of $D$ and $R_j$. On this probability space define the bounded output matrix
$$
 M_j=I-t F_j(D+R_j)^{-1}F_j^\dagger .
$$
Then
$$
 \frac{Z_{j-1}}{Z_j}=\mathbb E_j|\det_{\mathbb C} M_j|^{1/2},
 \qquad \|M_j\|\le1,\qquad
 \frac{Z(t,F)}{Z_0}=\prod_{j=1}^{b}
                 \big(\mathbb E_j|\det_{\mathbb C} M_j|^{1/2}\big)^{-1}.  \tag{2}
$$
Subtract the rank-four perturbation in the finite-rank relative Majorana determinant; continuity gives the zero numerator at a saturated stratum of $D+R_{j-1}$. Where $D+R_j$ has zero weight, its null direction is also killed by $D$ and $R_{j-1}$, so the preceding weight vanishes there too. At invertible fields put $G=F_j(D+R_j)^{-1}F_j^\dagger$. The identity for the Hermitian part of an inverse gives
$$
 G+G^\dagger=2F_j(D+R_j)^{-\dagger}R_j(D+R_j)^{-1}F_j^\dagger
                  \ \ge\ 2tG^\dagger G .
$$
Thus $I-2tG$ is a contraction, and so is its average with $I$, namely $M_j$. This proves (2) without division by the massless weight on a topological sector.

For a fixed finite list the complete normalized positive envelope is uniformly bounded along a sequence of cutoffs if and only if there exist $\epsilon,\delta>0$ such that at every step and every cutoff of that sequence
$$
 \Pr_j\big(\sigma_{\min}(M_j)\ge\epsilon\big)\ge\delta .             \tag{3}
$$
Indeed (3) bounds each expectation in (2) below by $\delta\epsilon^2$ for $\epsilon\le1$ because the matrix size is at most four. Conversely if the product in (2) is bounded by $1/c$ then each expectation is at least $c$ since all factors before inversion are at most one. On the event $\sigma_{\min}(M_j)<(c/2)^2$ the determinant square root is less than $c/2$. Its complement therefore has probability at least $c/2$. The same proof with $R_0=0$ and a single block equal to the full output makes $I-2tG$ unitary, giving $M=(I+(I-2tG))/2$; its smallest singular value is half the distance from $-1$ to that unitary spectrum. At a central flat field for the twelve-row probe $tG=I$ by projection of $(D+tF^\dagger F)u=F^\dagger v$ onto the kernel and the invertibility of $F$ there. The corresponding normalized positive-probe law concentrates on these central orbits as $g\downarrow0$, so $M\to0$ in probability at fixed cutoff.

The probabilities in (3) are under successive positive physical probes, which retain a previously unsaturated exact kernel as soon as its last required rows are added. A four-row test on the original vacuum cannot see an eight- or twelve-dimensional kernel. Estimate (1) shows an actual logarithmic loss in the original unconditioned native integrals. Establishing (3) on the specified logarithmic coupling trajectory remains the dynamical step.

**Reduction to scalar quadratic insertions.** In (2) choose each block to be a single definite-chirality quaternionic line, of complex dimension two. Write $\varepsilon_j=\pm1$ for that chirality, so $\gamma_5F_j^\dagger=\varepsilon_j F_j^\dagger$. The Hermitian operator $\gamma_5(D+R_j)$ commutes with the adjoint charge antiunitary, whose square is $-I$. The compression on the $j$th line is
$$
 F_j(D+R_j)^{-1}F_j^\dagger
 =\varepsilon_j F_j[\gamma_5(D+R_j)]^{-1}F_j^\dagger .
$$
It is Hermitian and commutes with the quaternionic antiunitary on a single line. Each eigenvalue has even complex multiplicity, so this entire two-by-two matrix equals a real scalar times $I$. The contraction inequality in (2) puts that scalar between $0$ and $1/t$. Consequently one only needs a strict bound below one for each of the following actual normalized **quadratic** insertions on the indicated positive-probe measures:
$$
 \frac{Z_{j-1}}{Z_j}
 =1-\frac t2\,\mathbb E_j\operatorname{Tr}
           [F_j(D+R_j)^{-1}F_j^\dagger]\ \in[0,1].                 \tag{4}
$$
The expression under the expectation is taken only on the support of that probe's vacuum. At a configuration first saturated at step $j$ the scalar equals $1/t$ and (4)'s pointwise vacuum ratio vanishes exactly. The first single-line update has $Z_1=Z_0$ at every cutoff: on invertible fields the unperturbed inverse exchanges chiralities and has zero compression there, and on massless kernels of dimension at least four a rank-two row cannot saturate the original variables. Later line updates retain the off-diagonal chiral contractions. The estimates at points of the *unmodified* measure in (1) do not imply a strict bound on these later tilted expectations.

For the original Wilson–Majorana hierarchy use instead the actual [imaginary chiral probe](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/research/stage35_20261124/sources/full_block_source_probe.md). With $H=\gamma_5D_W$ in physical units, the probed positive density is the modulus of the Majorana Pfaffian of $C\gamma_5(H+iR_j)$. The initial absolute vacuum partition is $Z_{\rm abs}$, the final positive probe integral is denoted by $Z_b$, and the original real signed partition by $Z_m$. Under the $j$th probed law,
$$
 F_j(H+iR_j)^{-1}F_j^\dagger=z_j I_2,\qquad
 \frac{Z_b}{|Z_m|}
 =\frac{Z_{\rm abs}}{|Z_m|}
       \prod_{j=1}^b\big(\mathbb E_j|1-it z_j|\big)^{-1}.          \tag{5}
$$
For the first identity write the charge antiunitary as $J$ followed, in matrix notation, by complex conjugation (thus $J$ is the unitary skew matrix in this sentence). The complex-linear transpose operation $B\mapsto J B^T J^{-1}$ fixes $H$ and $R_j$ since they are Hermitian and commute with the antiunitary. It fixes $H+iR_j$ and its inverse, and the charge-intertwining compression is fixed by the same operation on the two output coordinates. A two-by-two complex matrix fixed by skew transpose is a scalar. The inverse identity gives $\operatorname{Im}z_j\le-t|z_j|^2$, hence $|1-2it z_j|\le1$ and $|1-it z_j|\le1$. Removing the last rank-two mass in the absolute Majorana determinant now gives $|1-it z_j|$. Any null vector after the positive semidefinite imaginary addition lies in the common kernel of $H,R_j$ and therefore in the preceding kernel as well. This justifies (5) on all sectors after integration. Unlike the native positive vacuum, the Wilson bound on the physical signed normalization also requires the average-sign factor in (5).
