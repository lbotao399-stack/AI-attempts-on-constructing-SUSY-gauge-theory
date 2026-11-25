# Physical odd-sector exclusion at negative Wilson mass of order the squared coupling

Use the spatial torus, stiffness and spatial Neumann threshold $d=d_s$ of the [conditional box estimate](spatial_slice_neumann_gap.md), with $L=\lfloor(64\sqrt d)^{-1}\rfloor$, spatial volume $M=N^3$, time extent $n\ge3$ and $N\ge2L$. On $\beta=4\log N/K$, $K>0$, for every sufficiently large $N$ and every original bare mass $-d/2\le m\le0$, the two top physical transfer eigenvalues satisfy
$$
 \log\frac{\Lambda_+(m)}{\Lambda_-(m)}
 \ge \log(1+m+d)-C dM\,2^{-L^3}
 \ge d/4 .
\tag{1}
$$
Here $+$ and $-$ are the even and odd fermion-parity sectors. In particular at every such negative mass the odd ground energy relative to the even maximum grows in physical units at least as $c_KN/(\ell\log N)$ at fixed side $\ell$. The original thermal odd probability at any $n\ge3$ obeys
$$
 p_-(n;m)\le
 \frac{6M(1+m+d)}{m+d}
 \exp\{-n[\log(1+m+d)-C dM2^{-L^3}]\}.
\tag{2}
$$
The estimates refer to the full original gauge-integrated Wilson transfer.

**A spatial comparison action.** Use the fixed partition into disjoint spatial boxes on every time slice of the [conditional estimate](spatial_slice_neumann_gap.md). A box is bad when its internal Neumann covariant spatial half Laplacian has smallest eigenvalue at most $d$. In the comparison action alone add a site-diagonal scalar $d$ at all sites of each bad box, determined by its internal spatial links at this time. Let $V_{\rm bad}$ be the total number of bad-box sites on one slice. The scalar is gauge invariant, time-local and acts on the entire original spin-color fiber. Dropping the positive spatial bonds between boxes shows, on every gauge history,
$$
           W_s+d\,1_{\rm bad}\ge dI ,
$$
with $W_s$ the original half spatial Laplacian. On any bad block this follows from its nonnegative Neumann form; on every other block it follows from the definition of good. The full Dirac operator of this comparison action, for either temporal seam and at every mass in the displayed interval, consequently has real part at least $(m+d)I$. Its real Pfaffian is positive by mass continuation. The spatial-only block of its Dirac matrix has real part at least $(1+m+d)I$. Factoring this block from the determinant and expanding the temporal hop logarithm as in the [positive-mass winding bound](ground_state_wilson_parity.md) therefore bounds its odd fraction by
$$
        p_{-,{\rm aux}}(n)\le6M(1+m+d)^{1-n}/(m+d).
\tag{3}
$$
This expansion uses only the temporal step norm one and the spatial-block inverse norm at most $(1+m+d)^{-1}$. The same site scalar enters the action at either seam, so no spatial diagonal or normalization changes between the two closures.

**The cost of one bad box in the comparison ensemble.** Fix one box of volume $v$ at one time and all links except its internal spatial links. All other box flags are fixed, including on the other slices. Temporarily force the scalar $d$ on this box for all internal links, and keep every other comparison scalar at its actual value. Conditional on this exterior the forced Pfaffian is a polynomial in the internal link quaternion entries, of the original one-link trigonometric degree at most 24. It is positive on every internal configuration owing to the same global lower bound. The proof of the [box estimate](spatial_slice_neumann_gap.md) thus applies before normalization of this conditional measure, giving bad probability at most $2^{-2v}$.

On a bad configuration the forced and unforced comparison weights agree. On a good configuration interpolate the scalar on this box from zero to $d$, retaining all other masses. Throughout the interpolation the real part $H$ of the spacetime Dirac matrix $D$ obeys $H\ge (m+d)I\ge dI/2$ and $H\ge W_s-dI/2$. The temporal unitary Laplacian is positive on either seam. Their convex combination gives
$$
        H\ge W_s/4+dI/4,\qquad
        0\le\operatorname{Re}D^{-1}\le H^{-1}\le4(W_s+dI)^{-1}.
\tag{4}
$$
Indeed conjugating $D$ by $H^{-1/2}$ gives $I+iJ$ with $J$ Hermitian, and $\operatorname{Re}(I+iJ)^{-1}=(I+J^2)^{-1}$. The diagonal spin-color trace of the last resolvent is uniformly bounded. To see this expand $e^{-sW_s}$ into nearest-neighbor spatial walks: each path's parallel transport has operator norm one, so its diagonal block norm is bounded by the diagonal free heat kernel. Integrating $e^{-sd}$ bounds the diagonal by the normalized spatial sum of $(d+\sum_i(1-\cos p_i))^{-1}$ in the three spatial momentum directions. The zero mode costs $1/(Md)\le C$, since $N\ge2L$ and $d$ is sufficiently small. In the shells of integer momentum radius $k\ge1$ there are at most $C(k+1)^2$ points and each summand is at most $CN^2/k^2$, so their normalized sum is bounded. The spin-color dimension is fixed and $n$ does not enter.

The derivative of the real log Pfaffian with respect to the scalar on the target box is one half the real trace of $D^{-1}$ there. By (4) it lies between zero and $Cv$. Integrating gives a ratio of forced to unforced weights on a good box at most $e^{Cd v}$. This bound also holds on the bad event, where the ratio is exactly one. Consequently the true comparison conditional probability of a bad box is at most $e^{Cd v}2^{-2v}\le2^{-v}$ for sufficiently small $d$, independently of its exterior, the time period and the mass in the stated interval. In the positive antiperiodic comparison ensemble it follows at each time that
$$
                  \mathbb E_{\rm aux}V_{\rm bad}\le M 2^{-L^3}.
\tag{5}
$$

**Restoring the original action.** In the [canonical coherent convention](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) the spatial mass changes only $B_m$, whose eigenvalues are at least $1+m$. The comparison adds a nonnegative diagonal of rank at most $6V_{\rm bad}$ and norm at most $d$. This statement remains true for the gauge-dependent scalar at each fixed spatial link configuration: the coherent overlap and the two pair shears are mass independent, and the same Grassmann integral gives $\det B\,\Gamma(B^{-1})$ for each spatial matrix $B$. Under the fixed complementary occupation identification this middle operator is the full exterior action of $B^T$. Thus after congruence by the inverse square root of the unmodified middle factor, all its eigenvalues are products of eigenvalues of the one-particle relative matrix or its transpose. That matrix has spectrum in $[1,1+d/(1+m)]$ with at most $6V_{\rm bad}$ eigenvalues different from one. Consequently the original and comparison Fock densities satisfy the pointwise Loewner bounds
$$
      e^{-12d V_{\rm bad}}F_{\rm aux}\le F_m\le F_{\rm aux}.
\tag{6}
$$
The same fixed pair congruences preserve these inequalities. The electric convolution and the Gauss restriction preserve them in the electric transfer presentation and separately on each parity sector. The upper inequality therefore gives $Z_{-,m}\le Z_{-,{\rm aux}}$ by eigenvalue min–max and summing $n$th powers. The lower comparison for the full physical trace gives
$$
 Z_m\ge Z_{\rm aux}\,
 \mathbb E_{\rm aux}\exp\!\left[-12d
       \sum_{t\;\mathrm{time\ slices}}V_{\rm bad}(t)\right]
 \ge Z_{\rm aux}\exp[-12ndM2^{-L^3}].
\tag{7}
$$
The first right-hand trace inserts the indicated scalar gauge multiplier at every slice; the path-integral ratio is its expectation in the positive complete comparison vacuum. The second inequality is Jensen's inequality and (5). No positivity assumption on the original negative-mass Pfaffian enters (6)–(7). Combining (3) and (7) proves (2). At fixed spatial volume take $n$th roots and then $n\to\infty$ using the compact transfer eigenvalue series. Since $M2^{-L^3}\to0$ on the spatial logarithmic trajectory, this proves (1) and forces the original largest eigenvalue into the even sector. The interval obtained here has an explicitly small constant in $d$; locating a soft-mass zero below its lower endpoint still requires the original physical Ward condition.
