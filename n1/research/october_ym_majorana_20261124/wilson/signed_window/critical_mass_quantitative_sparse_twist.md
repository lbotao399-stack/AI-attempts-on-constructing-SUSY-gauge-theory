# An explicit shrinking valence interval for the Wilson twist crossing

For Li Botao, independent OpenAI Codex calculation. Fix $K>0$, independent $0<b_{\rm sea},b_{\rm val}<b_{\rm pole}$ and the cofinal cubic grids of [the signed half-plane theorem](critical_mass_signed_half_plane.md), with $V=N^4$, $\beta=4\log N/K$. There is a fixed $D>0$ for which one can use the explicit reference mass $-\delta_N$ in [the sparse twist-index alternative](critical_mass_sparse_twist_index.md), where
$$
               \delta_N=D\,[(1+\log\beta)/\beta]^{1/8}.               \tag{1}
$$
On one event of asymptotically full mass for the original maximum of all $(c/\beta)^k$-weighted source comasses, uniformly at prescribed real $-b_{\rm sea}/\beta\le m\le0$ and every real sea seam, each field has a real $w\in[-\delta_N,-b_{\rm val}/\beta]$ such that
$$
                 \sup_{z\in U(1)^4}s_{\min}(D_{w,z})\le(1+4\pi)/N.   \tag{2}
$$
Either the reference mass already has a singular value at most $1/N$ at some twist, or an exact twist zero occurs in $(-\delta_N,-b_{\rm val}/\beta)$. At each prescribed sea mass there is a deterministic valence mesh point in the displayed interval where the bound $(2+4\pi)/N$ has signed vacuum weight at least $(1-o(1))/(2+N\delta_N)$ simultaneously at every real sea seam. The same conclusions for the pure gauge law use its quenched half-plane bound.

**Hot islands at a shrinking threshold.** Below put $\delta=\delta_N$. The square estimate (1)–(2) of [the sparse calculation](critical_mass_sparse_twist_index.md) permits an adjoint chord threshold $c_0\delta$ with fixed sufficiently small $c_0>0$. A hot face then has fundamental defect at least $c_0^2\delta^2/8$, since its adjoint chord is $2|\sin\theta|$ when its fundamental trace is $2\cos\theta$. The [subpole exponential moments](critical_mass_subpole_curvature_clusters.md) imply that $k\le\eta\beta$ specified hot faces have jointly normalized weight at most
$$
 C\exp[-c\beta\delta^2 k]+Ce^{-c'\beta^2}.                         \tag{3}
$$
Indeed the polynomial factor $\beta^{3k/2}$ is absorbed since $\beta\delta^2/\log\beta\to\infty$; the bounded exponential test in the proof is independent of the defect threshold. Take $R=\lceil C_1\delta^{-2}\log N\rceil$ and $h=\lceil C_2\delta^{-2}\rceil$. A rooted depth-first traversal of a connected $h$-set at distance $10R$ gives at most $6V[C(1+R)^4]^{2h}$ choices. Its logarithm is at most $K\beta+O(h\log\beta)$. With $C_2$ sufficiently large depending on $K$, (3) excludes every such set outside weight $e^{-c\beta}$. Here $h\log\beta=o(\beta)$ and $h\le\eta\beta$. The one-face estimate and Markov give hot fraction at most $e^{-c\beta\delta^2}$ after decreasing $c$, outside weight tending to zero. The [pure half-stiffness and signed extensive pressure comparison](critical_mass_subpole_twist_crossing.md) in fact gives $E/V\le C_3/\beta$ outside weight $e^{-cV}$ for sufficiently large fixed $C_3$: the upper is $\exp[-C_3 V/2+O(V)]$ after including the bound $9^{6V}$ for the weighted full source maximum. All three conditions hold on a common gauge event. These arguments also apply in pure gauge.

**Low energies in the twist frame.** In the notation of the sparse calculation $J=H^2+C'\mathbf1_B\ge\delta^2/8$, where $H=\gamma_5D_{-\delta,z}$ and $B$ consists of the bounded neighborhoods of hot faces. For $|v|\le\delta/8$, conjugating $J-v^2$ by $e^{s\operatorname{dist}(\cdot,B)}$ changes its norm by $C(e^{2s}-1)$ with absolute $C$. Taking $s=c\delta^2$ gives conjugated inverse norm at most $C/\delta^2$. The bound (3) there is at most $C\delta^{-2}\sqrt{12V}e^{-c\delta^2R/2}\le N^{-10}$ by choosing $C_1$ large. Also $hR=o(N)$ and $R\to\infty$. Its adapted sitewise phase and four derivatives therefore exist with the stated cluster supports. Suppose the reference singular value exceeds $1/N$ at every twist. The low-to-low Sylvester inverse costs at most $N/2$ against forcing $C(1+h)N^{-10}$; every other off-sign block costs at most $C(1+h)/\delta$. Thus the norm of $N\partial_\mu P$ for the negative spectral projection $P$ is at most $C(1+h)/\delta$ in the adapted frame.

Fix a compactly supported smooth scalar probability density on $[-1,1]$. Let $f$ be the convolution of $\mathbf1_{[-B_0-1,0]}$ with its rescaling to $[-\delta/16,\delta/16]$, where $B_0$ is a fixed upper bound on $\|H\|$ for both free and interacting matrices. It agrees with the negative step on the spectrum outside $(-\delta/8,\delta/8)$. Use the Fourier normalization $f(X)=\int\widehat f(t)e^{itX}\,dt$. The Fourier transform of the interval is bounded by $C/(1+|t|)$ and the mollifier factor decays faster than every fixed inverse power of $1+\delta|t|$. In particular
$$
 \int|\widehat f(t)|\,dt\le C(1+|\log\delta|),\qquad
 \int |t|^j |\widehat f(t)|\,dt\le C_j\delta^{-j},\quad 1\le j\le5.  \tag{4}
$$
For the derivative in direction $W_\mu=N\partial_\mu H$ the differentiated exponential integral bounds the operator norm by $C\delta^{-1}\|W_\mu\|$. The same formula bounds its trace norm by $C\delta^{-1}\|W_\mu\|_1$. The rank argument of the sparse calculation gives ranks at most $12|B|$ and $24|B|$ for the differences $P-f(H)$ and their first derivatives respectively (with or without scalar factor $N$). Telescoping the five normalized trace factors thus replaces $P$ by $f(H)$ with error at most $C[(1+h)/\delta]^4 |B|/V$. The normalization here is $V^{-1}$ after inserting $N$ at each of the four derivatives.

Conjugate this smooth product back to the uniformly distributed spin-twist frame at each $\theta$. The undifferentiated matrix becomes the ordinary uniformly twisted $H$. The four derivative insertions become $W_\mu^{\rm flat\ phase}+\Delta W_\mu$, where $W_\mu^{\rm flat\ phase}=N\partial_\mu H$ for the uniformly distributed phases on the *interacting* links. Each $\Delta W_\mu$ has norm at most $C(1+h)$ and rank at most $C(1+R)^4$ times the number of hot faces, since the site-phase edge differences are supported in the enlarged cluster neighborhoods. The derivative of $f$ is linear in its insertion and covariant under fixed unitary conjugation. Using its trace-norm bound for one changed insertion and its operator-norm bound for the three others shows that dropping all four differences costs at most
$$
        C[(1+h)/\delta]^4(1+R)^4 e^{-c\beta\delta^2}=o(1).
$$
This avoids treating the adapted frame as a constant function of the twist when differentiating the physical projector. From now on every $W_\mu$ is computed using the original uniformly distributed phases, with $\|W_\mu\|\le C$.

**Rooted comparison without a boundary term.** At each site $x$ choose a separate color frame by transport from $x$ along the coordinate-ordered shortest paths to every site, using centered coordinate representatives. If $U^x(x+y,\nu)$ is a bond in that frame and $d(0,y)$ is the periodic graph distance, then
$$
 V^{-1}\sum_{x\;\mathrm{sites}}
    \|\operatorname{Ad}U^x(x+y,\nu)-I\|^2
 \le C(1+d(0,y))^2(E/V+N^{-2}).                                    \tag{5}
$$
For a bond away from a coordinate cut the comparison loop is a product of at most $d(0,y)+1$ translated or conjugated elementary plaquettes. Squaring its telescoping bound and averaging all base sites gives (5) as in [the rooted vacuum estimate](critical_mass_anchored_normalization.md). On a centered-coordinate cut $d(0,y)\ge N/2-1$ and the $N^{-2}$ term and bounded chord suffice, also for a flat field with global holonomy. Reverse bonds use the neighboring displacement. Uniform scalar spin phases multiply the two operators being compared identically.

In the smooth Chern trace represent each of the four differentiated functions by the integral of
$$
 it\, e^{it(1-u)H} W_\mu e^{ituH},\qquad 0\le u\le1 ,
$$
against $\widehat f(t)$. Represent the first $f(H)$ by its undifferentiated Fourier integral. For fixed five real times and four $u$'s, strip off the four time prefactors, and put $S$ equal to the sum of the absolute values of the five times. The remaining product contains unitary factors and four bounded $W$'s. We claim its normalized trace differs from the entirely free one by at most
$$
                     C(E/V+N^{-2})(1+S)^4.                          \tag{6}
$$
Take each diagonal spin-color entry at $x$ in the separate frame rooted there. Telescope the matrix product between the interacting and free factors, with the flat factors on the right. For an exponential difference use Duhamel's exact formula with $H-H_0$ between the interacting and free propagations; its absolute integration length is the magnitude of that exponent's time. For a changed derivative insertion use $W_\mu-W_{0,\mu}$. Here $H_0,W_{0,\mu}$ denote the **free matrices at this same negative reference mass and uniformly distributed twist**. Every interacting factor to the left has bounded norm, and each of the two changed operators is a fixed sum of nearest-neighbor hops with coefficient controlled by the changed bond in (5).

In each resulting term expand its remaining interacting **left** prefix about the free prefix, now telescoping from the other end so that the newly created error has only free factors to its left. The prefix includes any left-hand partial propagation from the first Duhamel formula. This exact second expansion leaves two types of terms. One changed hop with both prefixes free has total counting and integration cost at most $C(1+S)$. Two changed hops, with a possibly interacting product between them and free factors outside, have total cost at most $C(1+S)^2$. Two changes in a single propagation are included by integration in its partial time interval. All intermediate products have bounded norm.

The free product to the right acts on the unit vector at $x$ to give a translated deterministic vector $\psi_x(x+y)=\psi_0(y)$. The adjoint free left product similarly gives $\phi_x$. Both norms are bounded, and
$$
          \|d(x,\cdot)\,\psi_x\|+\|d(x,\cdot)\,\phi_x\|\le C(1+S).
$$
Indeed the multiplication by the real graph distance has bounded commutator with each free nearest-neighbor $H_0,W_{0,\mu}$ since the distance difference along a bond is at most one. Its commutator with a free propagation of time $t$ costs at most $C|t|$ by the differentiated exponential integral. Commute the distance through the bounded finite product to the original vector of distance zero. Applying (5), the average over $x$ of the squared norm of a changed hop acting on either free vector is at most $C(E/V+N^{-2})(1+S)^2$, including an adjoint hop acting on the left vector. In every two-change term use the operator norm on the middle interacting product and Cauchy–Schwarz in $x$ on the two changed-vector norms. The cost before the two time/counting factors is $C(E/V+N^{-2})(1+S)^2$.

In a one-change term the two free vectors have the same fixed color as the original root vector since every free factor acts identically on the three colors. Sum over these three root colors before estimating. At a changed bond the color factor is exactly $\operatorname{tr}_{\mathbf3}(Q-I)=-\|Q-I\|_{\rm HS}^2/2$ for the real orthogonal adjoint transport $Q$, also for its inverse. All spin matrices and uniform twist phases are independent of color. After summing sites $x$, (5) and the finite color dimension bound this single contribution by
$$
 C(E/V+N^{-2})
 \sum_{y\;\mathrm{displacements}}
 (1+d(0,y))^2 |\phi_0(y)|\,|\psi_0(y+\hat\nu)|
 \le C(E/V+N^{-2})(1+S)^2 .
$$
The final inequality is Cauchy–Schwarz with one distance weight on each vector, shifting it by at most one for the neighboring argument. The individual propagation and insertion changes consist of a fixed number of such directed bonds. Including their time/counting factors and summing the four spin components proves (6), uniformly on the twist torus.

The time weight restoring all four derivatives is $\prod_{j=1}^4|t_j|$. Since $(1+S)^4\le C(1+\sum_{j=0}^4 |t_j|^4)$, (4) integrated in the five independent times gives the total error in the normalized alternating Chern trace at most
$$
                   C(E/V+N^{-2})\,\delta^{-8}(1+|\log\delta|).       \tag{7}
$$
The undifferentiated time alone has the logarithmic zeroth moment; assigning its fourth power instead uses its fourth moment. This proves (7) without an exponential constant in a hopping-polynomial degree. The fixed integration volume and normalization of the second Chern character only change $C$.

On the free spectrum $f$ agrees with its negative projector and gives its derivative because the free gap is at least $\delta$. Its integrated character has absolute value three. At (1), using $E/V\le C_3/\beta$, the limsup of (7) is at most $C/D^8$. Increasing the fixed $D$ makes this less than $1/4$. All sparse-frame and low-rank errors tend to zero. Integrality then gives equality with the free character for all large $N$ whenever the reference singular alternative failed. Homotopy to positive bare mass yields the zero in (2). The common half-plane unmarked event excludes every zero at $w\ge-b_{\rm val}/\beta$ and $\delta_N>b_{\rm val}/\beta$ eventually. Uniform comparison of every twist with the selected twist costs $4\pi/N$. The [positive-lift mesh and signed seam comparison](critical_mass_subpole_twist_crossing.md) now give the deterministic statement with at most $2+N\delta_N$ endpoints and $o(N^{-1})$ total-variation error common to all sixteen sea seams. These estimates fix a rate for a vanishing valence interval at physical singular resolution; the valence mass is independent of the prescribed sea tuning.
