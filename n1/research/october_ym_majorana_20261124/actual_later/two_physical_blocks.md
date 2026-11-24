# Two consecutive physical Wilson–Majorana blocks as one compact integral

Human operator Li Botao. Derivation by OpenAI Codex, 24 November 2026. Use the original fine Wilson operator, signed mass $|m|\le1/2592$, ordinary thermal spin structure, two successive side-three gauge kernels at the same $g$, two normalized Majorana kernels and every original source. The final field $V$ satisfies a sufficiently small fixed plaquette-curvature bound, with arbitrary coarse holonomies. The argument below treats the first physical output as input to the second by integrating the entire history. It supplies a volume-uniform bound at fixed sufficiently small $g$ for this actual second output. Its constants are allowed to depend on the number of blocks.

## Nested Haar coordinates and the exact fermion body

Write $U_0,U_1,U_2=V$ for the three gauge fields. Use the actual rooted tree with 80 edges in each first-layer cell. Its fiber frames have probability Haar, and integrating the nonforest links keeps their complete source endpoint rotations. The remaining root gauges act on $U_1$ and by the same constant root transformation throughout the corresponding fine cell. They preserve the fine tree identities. Use them to fix the second-layer tree and keep its 80 more Haar frames per final cell. The induced changes in already integrated fine nonforest coordinates are left and right Haar translations at fixed second-layer frames. This constructs a product Haar measure on both sets of nonforest links and on $80(81+1)$ independent orbit matrices per final cell. The final vertex gauges act covariantly. The fine-source endpoint rotation is the full product of these two levels of frames.

In these coordinates both forest averages are constant. Their product $Q_{(2)}=Q_2Q_1$ has one block row on each $9^4$ fine-site cell, with coefficient $1/81$ times the identity on every fine spin-color column. It is a coisometry. Now write

$$
 U_{1,e}=E(V)_e W_{1,e},\qquad
 U_{0,e}=E(U_1)_e W_{0,e}
$$

on the respective nonforest links; on forest links the identities are understood. Choose first the level-1 variables, then translate the level-0 variables at this given $U_1$. This triangular map preserves product Haar exactly. The zero fluctuation has fine staircase $E(E(V))$. Within one final cell there are $81\cdot244+244=20008$ independent group links, hence $60024$ Pauli variables. Every fine or intermediate link depends on relative variables and the final gauge links in a fixed number of neighboring terminal cells. This property is uniform in the terminal volume, including periodic identifications.

The [exact repeated Majorana identity](../wilson/intrinsic/iterated_cycle_body.md) has $c_2=(1-3^{-2})/2=4/9$ and mean $Q_{(2)}\lambda_0/3$. In particular its normalization after integrating the intermediate spinor is $c_2^{6V_2}$, where $V_2$ now denotes the number of terminal cells. With the original fine charge matrix $C$ the skew precision for the fine Gaussian at any chosen center is $C L_*$ with

$$
 L_*=D_W(U_{0,*},m)+\tfrac14 Q_{(2)}^\dagger Q_{(2)} .
 \tag{1}
$$

At the zero fluctuation every link internal to each fine $9^4$ cell is identity. Drop positive Wilson differences crossing these cells. The Neumann Laplacian on a side-nine interval has first nonconstant eigenvalue $4\sin^2(\pi/18)$. Its four-dimensional product has the same first nonzero eigenvalue. The Wilson real part is one half of its quadratic form, while $Q_{(2)}^\dagger Q_{(2)}$ projects onto the cell-constant spinors. Thus

$$
 \operatorname{Re}L_*(0)\ge
 \left[\min\{\tfrac14,\,2\sin^2(\pi/18)\}-1/2592\right]I>0
$$

for **every** final coarse connection. The box is lifted with its seam frames, or its boundary is placed between terminal cells. Small compact center shifts preserve this gap by the finite Wilson word estimate. No gap of (1) at unrestricted rough histories is assumed.

## Curved relative coercivity for the actual two-level gauge action

Write $Z_\ell=\sum_e V_{g,\ell,e}$ for the exact nonnegative normalized conditional kernel energies of the transition from level $\ell-1$ to $\ell$. The true dimensionless joint gauge action is $S_W(U_0)+Z_1+Z_2$ with the independent kernel constants restored below. For $\ell=0,1$ use those plaquettes whose position in the nested staircase forces identity for **all** final $V$. Equivalently, a plaquette in directions $\mu,\nu$ is included unless both base coordinates in those directions are on the last layer of a side-$3^{2-\ell}$ cell. Let $E_\ell^{\rm int}$ sum the squared fundamental chords of these actual plaquettes. Each of the original side-three certified filling plaquettes at level $\ell$ lies in this set: its immediate-step staircase plaquette is identity at arbitrary input to the reconstruction. Let $T_e$ be the straight triple along level 0 for the level-1 edge $e$. The [original averaged filling (5)–(10)](../../stage40_20261124/compact/averaged_compact_coercivity.md) gives

$$
\begin{aligned}
 \sum_e\|U_{1,e}-T_e\|^2&\le56 E_0^{\rm int}+Z_1,\\
 \sum_{\substack{e\\\mathrm{nonforest,\ level}\ \ell}}\|I-W_{\ell,e}\|^2
           &\le3408 E_\ell^{\rm int}+54 Z_{\ell+1}\qquad(\ell=0,1).
 \tag{2}
\end{aligned}
$$

The first line uses four times the certified path-dispersion constant 14. For an included level-1 plaquette, every plaquette in the thin $3\times3$ fine surface is included at level 0. A fine face can be an ultimate double boundary only when its offsets are both two and its parent is a double boundary. The nine-child surfaces of a fixed orientation based at distinct coarse sites are disjoint. Replacing the four parent edges by their triples costs at most the sum of their four mismatches. Filling the thin boundary costs the sum of the nine fine plaquette chords by unitary telescoping of their exact ordered conjugates. Squaring the two sums using Cauchy–Schwarz and summing the six possible incidences per coarse edge gives

$$
 E_1^{\rm int}\le18 E_0^{\rm int}
            +48\sum_e\|U_{1,e}-T_e\|^2
 \le2706 E_0^{\rm int}+48 Z_1 .
 \tag{3}
$$

All statements hold on periodic quotients with the original occurrences counted. Let $\mathcal S_{\rm rel}(w)$ be the gauge action with the Wilson energy of each finest plaquette replaced by $2\|I-U_{0,p}E(E(V))_p^{-1}\|^2$; $w$ denotes real Pauli vectors for all $W$. The two normalized energies are unchanged. It dominates $2E_0^{\rm int}+Z_1+Z_2$. Equations (2)–(3) give

$$
 \mathcal S_{\rm rel}(w)\ \ge\
 \frac{\sum_{\ell,e}\|I-W_{\ell,e}\|^2}{3408\cdot2707+54}.
 \tag{4}
$$

Indeed the coefficients of $E_0^{\rm int},Z_1,Z_2$ before comparison are $3408\cdot2707$, $3408\cdot48+54$ and $54$. The bound deliberately uses the larger common reciprocal. If $|w_e|\le3\pi$, the fundamental chord is at least $|w_e|/(3\pi)$. At $w=0$ all relative plaquettes and kernel energies vanish together with their first fine derivatives. The Hessian in relative coordinates therefore has a strict volume-independent lower bound at the zero fluctuation after the following corner correction.

The original action minus its zero value and minus $\mathcal S_{\rm rel}$ equals the sum of the finest corner errors $-2\operatorname{ReTr}[(U_{0,p}E_p^{-1}-I)(E_p-I)]$, $E_p=E(E(V))_p$. Every $E_p$ is identity or an actual coarse plaquette, so the local second Taylor remainder about **any** real Pauli background is at most $C\delta\sum_{e\ {\rm in\ stencil}}|w_e|^2$ when final curvature is bounded by $\delta$. This uses uniformly bounded real first and second derivatives of the finite group words. Repeated incidences in a terminal cell have finite, volume-independent multiplicity.

There is a shifted version of (4). For $\|v\|_\infty$ small and $|w_e|\le3\pi$, the second-order relative increment $\mathcal S_{\rm rel}(v+w)-\mathcal S_{\rm rel}(v)-\nabla\mathcal S_{\rm rel}(v)w$ differs from $\mathcal S_{\rm rel}(w)$ by at most $C\|v\|_\infty\sum_e|w_e|^2$. For a local Wilson term use its bounded third derivatives. For each of the 328 normalized kernels in a terminal cell, the true energy has a volume- and $g$-uniform global first derivative on real links. Indeed its log-normalizer derivative multiplied by $g^2$ is a probability expectation of the differentiated trace of the same finite paths multiplied by four. The outgoing link in a level-1 kernel also varies, and contributes one further finite word derivative. In a fixed small fine chart at the nested staircase, every 81-path mean has $|\sqrt{\det M}-1|<1/4$ by its exact common-path value. The local Haar normalizer theorem then bounds the second and third derivatives of the dimensionless energy there uniformly in $g$. Apply the [small/large local split (14)–(19)](../../stage40_followup_20261124/integration/curved_relative_stability.md) on its actual finite stencil: when all its $w$ components are small integrate the third derivative, otherwise the local sum of $|w_e|^2$ is bounded below by the fixed squared chart radius and pays the global first derivative and central Taylor terms. Summing gives the claimed bound. Reduce $\delta$ and the center ball once so the corner and shift losses consume less than half of the coefficient in (4) after the chord comparison.

## Near-stationary compact coordinates at the two-level center

Every row of the actual two-level gradient/Hessian has fixed finite terminal range, a finite number of fluctuation variables per terminal cell and uniformly bounded derivatives on the fixed complex tube just proved. The zero gradient is at most $C\delta$ by the corner bound. The real Hessian is uniformly bounded above and has the strict lower bound from (4). Use a fixed spectral ceiling above its maximum row sum in place of 32 in the [local-center proof](../compact_whitening/center.md). This changes only the polynomial preconditioner. The bounds on the row supports of powers of the complementary matrix use at most $C(n+1)^4$ terminal cells per row at power $n$, with $60024$ real coordinate types per terminal cell. The same weighted estimates $C(n+1)^4 q^n$ and $C(n+1)^8 q^n$ with some $q<1$ give the finite local contraction and its linked support version, since the polynomial factors are fixed at this depth. At $k\le C(1+\log(1/g))$ iterations its actual fine force, in the full nested gauge space, is bounded by $C g^2$ on the smaller analytic tube. This is the center used in (1). The only force equation solved is that of the true history gauge weight.

Apply the $p$-fold global group map of [map.md](../compact_whitening/map.md) to the product of **all** the relative input links about these centers. The finite-range matrix is now the full two-level multiplicative Hessian, including its mixed blocks. Fix $p$ using the entrywise convergent row/column envelope, then truncate its inverse-half approximation as in that proof. The group property, orientation, complex Jacobian walks, degree-one argument, support counts and weighted spectral residual require only the stated gap, uniform finite coordinate multiplicity and finite terminal stencil. Rotation covariance holds under the common terminal root gauges on these relative links. The shifted (4) yields gauge-collar stability with Gaussian exponent $a_*>0$, because the residual-force linear term costs at most a constant times $g^2$ per changed link after completing the square. The new group map and its volume-independent lower Lipschitz bound preserve this coercivity in the actual independent input chord metric. The Haar hard domains and the hard-good conditions concern only those input link points, uniformly over their actual output histories. Rough-coarse continuation uses the positive real normalizer ratio separately for each of the 328 actual conditional kernels, with the fixed extra reconstruction word lengths of the two levels.

## Every fermionic source and the full connected log

Freeze (1) at the center. Its inverse $G_*=L_*^{-1}$ has complete linked row, column and support-root bounds. For explicit dependence on the range $O(T)$ of the finite reconstruction, $T=1+\log(1/g)$, choose a fixed scalar $\lambda$ so $\|I-L_*/\lambda\|\le q_f<1$ on a fixed smaller outer coarse tube, using accretivity and boundedness. A matrix power of order $M$ has fixed endpoint range $C M$ and base range $C(M+T)$. Choose a sufficiently large fixed $M$ that $C(M+1)^4q_f^M<1/8$ for the endpoint row and column costs, including all the fixed coordinate types. At spatial exponent $b\le c/T^8$ and coarse radius at most $c/(1+T)^4$, Cauchy on each base ball costs at most two and its spatial weight stays bounded; reduce $c$ to fit the fixed $M$. The row and column sums of this grouped power are smaller than one half. Its additional support-root incidence is at most $C(1+T)^4$. In the series in blocks of $M$ powers a root can lie in any one factor; summation costs at most $C(1+T)^4\sum_{n\ge1} n2^{-(n-1)}$. The finitely many prefix powers obey the same type of bound. This gives polynomial in $T$ for $G_*$ and its source attachments, and also for the absolute central trace logarithm via the grouped matrix-log series and its singleton constant. All assertions hold for the signed mass in (1).

The exact reference shift is $\lambda_0=\xi+(3c_2)^{-1}G_*Q_{(2)}^\dagger\chi-G_*C^{-1}\eta_*$, with covariance $G_*C^{-1}$. Keep the external normalized lifted Pfaffian, the full retained central quadratic and all original-source cross and contact terms. The latter carry the actual orbit factors and remain in the gauge integrals. The complete compensator on an arbitrary compact history is

$$
 -\tfrac12\lambda_0^T C
       [D_W(U_0,m)-D_W(U_{0,*},m)]\lambda_0 .
 \tag{5}
$$

It is a sum of true nearest-neighbor finest hopping terms. It is zero at the center and does not involve an inverse at a rough field. At source radius $H$ for each unintegrated fine leg, chosen by (2) of the [joint Wick contraction](../wilson/later_collars/joined_fermion_collars.md), its rough per-term bound is $C H^2$ and its all-good bound is $C H^2 g r$. Here $H$ is bounded by a fixed polynomial in $T$ by the preceding inverse estimate; all orbital endpoint multipliers have bounded real norm. Assign each term whose complete short support touches a bad center to its unique enlarged collar. The exponential of all such terms in this collar costs at most $\exp[C H^2 v|\Gamma|]$ in the unintegrated coefficient norm, where $v\le C T^4$ bounds each base-dependence neighborhood and its root incidence. These are bounds before the common Wick integration. The joint matching lemma performs all actual covariance contractions, including inter-collar ones, with their enlarged supports and every scalar term. The integrated result may have a vanishing scalar at an individual history.

Choose a Gaussian hard cutoff according to the first-block budget with dimension $60024$ and the just obtained extra cost $C H^2 v|\Gamma|$ included **inside the cost of every affected collar cell**. More explicitly, let $n\le C T^8$ bound the enlarged collar size per bad center and $\Delta\le C T^8$ its overlap degree. If $A(T)$ bounds the preceding cost per collar cell plus the original scalar geometry, localized Jacobian and Gaussian normalization costs of [stability.md, (4)](../compact_whitening/stability.md), choose

$$
 r^2\ge 4\cdot60024+
   (2/a_*)[n(A(T)+3b)+\log(2\Delta^2+1024n/b)] .
$$

$A(T)$ is bounded by a fixed polynomial in $T$ by (5) and the compact-map estimates. The Gaussian probability of the good ball is at least $3/4$ by its second moment. The integrated rough rooted cost before attachment is at most $b/256$ by summing the geometric series of bad sets. Take $b$ as in the first-block budget with these geometry counts. The good gauge cubic and good (5) cost at most $C g$ times a polynomial in $T$. The kinetic and Jacobian tails cost a polynomial times $q^N$ and $(2\theta)^N$. With $N=\lceil A' T\rceil$ for a fixed sufficiently large $A'$, all the good and tail terms together have rooted Mayer cost at most $b/64$ for sufficiently small $g$. Shrink the norm radius of the original sources by a positive polynomial factor so that the mixed original-source and coincident contact terms at the frozen center have cost at most $b/64$. They contain at least one original source. The retained radius stays two. The core norm in (1) of the matching lemma is therefore below $b/8$, with slack for the scalar-only labels; (2) in that lemma pays the endpoint/kernel costs already included in $H$. Its enlarged elementary bound is at most $b/4$. The two overlap trees give the actual connected log bound $b/4$ for the relative integral. Every activity is evaluated on its fixed full input domain and its true geometric coarse supports under the same finite local maps; the real compact words and their holomorphic continuations agree on chart overlaps as in the first-block construction.

The external density is

$$
\begin{aligned}
 &\left[K_0^{328}\,c_2^6
       (g^3/(16\pi^2))^{20008}(2\pi)^{30012}p_r\right]^{V_2}
 e^{-[S_W(U_{0,*})+Z_{1,*}+Z_{2,*}]/g^2}
 \frac{\operatorname{Pf}(C L_*)}{\operatorname{Pf}C}\,J_{\Phi^p}(I)\\
 &\quad\times
 \exp\!\left[-\frac12\chi^TC
       \left(c_2^{-1}I-\frac{Q_{(2)}G_*Q_{(2)}^\dagger}{9c_2^2}\right)\chi\right],
 \qquad K_0=e^{4/g^2}/Z(4/g^2).
 \tag{6}
\end{aligned}
$$

Here $p_r$ is the actual $60024$-dimensional cell good-ball probability. Multiplying (6) by the relative hard-component sum is the original twice-blocked density. Its logarithm has a full rooted norm $\epsilon_2(g)$ bounded by the sum of $b/4$, the singleton absolute logarithm of the bracket times $e^b$, the rooted central fine Wilson and both normalized gauge energies divided by $g^2$, and the central Gaussian log, retained quadratic and Jacobian cycle bounds above. Each classical word is bounded at real compact fields before division by $g^2$ and has its actual finite center-dependence stencil; positive coarse radius may be decreased at fixed $g$ to give every such central term nonconstant norm at most one. The number of microscopic plaquettes and kernels per terminal cell is fixed. All terms are finite uniformly in the number of terminal cells.

The [68-channel anchored extraction](../../stage40_locality_20261124/extraction/covariant_complete_extraction.md) now applies with $\epsilon_2(g)$, these $b,\rho$ and the retained and marked radii. The per-site vacuum, six masses, forty derivative and twenty-one curvature coefficient sums are bounded respectively by $\epsilon_2,3\epsilon_2,20\epsilon_2/b,\epsilon_2/(3b^2\rho^2)$. Its equation (16) bounds the full remainder and (17) bounds all unmarked retained degrees at least four. The output spacing is $9a_{\rm fine}$. These statements concern the genuine second nonlinear gauge/fermion integral, on a fixed weak-coupling and small-coarse-curvature rectangle, with all intermediate histories retained. They do not furnish a common set of constants or a closed regular norm for arbitrarily many blocks.
