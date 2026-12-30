# One-link opening without a lower bound on the next singular value

Use A at main 2132234d97c878a75827fbc268fe8642d228f42d and the notation
of low_rank_pressure/ranks (R7), with $r=h+2$ and $H_r=\prod_{j>r}\sigma_j$.
Here $s$ alone denotes the
first restored singular value, **not** the number of kernel pairs.
All constants below are uniform on the indicated four-AP tori and fluxes.
The estimate is for the actual gauge density and one massless adjoint
Majorana polynomial. It controls a specified part of $H_r$ by $z_h$.
It permits arbitrarily many spectator singular values on either side
of the opening scale. Only the spectators in a fixed annulus enter the
count in the bound. A local inverse condition remains. The proof
in [averages](averages.md) also treats higher derivatives and
field-dependent spectral scales.

## A rectangular map for the first quartet

Use the actual Wilson positive projection
$P=(1+\mathrm{sign} H_W)/2$, $Q=(1+\Gamma)/2$ and
$J_{\rm spin}$ times complex conjugation of A/overlap_occupied_words_dec24.md
24–35. This paired antiunitary commutes with both projections.
For individual nonreal eigenvalues spectral_mass §1 uses the other
antiunitary obtained by multiplying by $\Gamma$. The half-overlap satisfies
$$
 D=QP+(1-Q)(1-P),\qquad
 \nu=\operatorname{Tr}[\Gamma(1-D)]=\operatorname{rank}Q-\operatorname{rank}P
$$
in complex dimensions. Work on $|\nu|=2h$. Let $F$ be the restriction
of $Q$ from $\operatorname{ran}P$ to $\operatorname{ran}Q$ if the first
space is smaller or equal. Otherwise take the adjoint restriction.
Thus $F$ is a tall quaternionic map with $h$ excess quaternionic rows.
Use the usual singular values in quaternionic dimensions. Equivalently
count each equal pair in its complex matrix once.

The two complementary restrictions in $D$ have the same interior
singular values with multiplicities. For instance, on the two-planes
of principal angles they are both multiplication by the cosine,
in suitable orthonormal frames. The unmatched directions at angle
$\pi/2$ give $h$ additional kernels in $D$ and the complementary
dimension count leaves $h$ additional units, besides paired slots.
More explicitly, the four intersection dimensions for
$(P,Q),(P,1-Q),(1-P,Q),(1-P,1-Q)$ in quaternionic units, denoted
$i,j,k,l$, satisfy $|j-k|=|i-l|=h$ and
$i-l=j-k$ since $Q$ has half the total dimension. The taller
restriction $F$ has $\min(j,k)$ kernel slots and $i$ units.
All unit slots have product one, including the $h$ additional units
of $F$ in the case $\operatorname{rank}P>\operatorname{rank}Q$.
Consequently
$$
 c_h=\operatorname{vol}_{\mathbb C}(F),\qquad
 \sigma_r=s_{\min}(F)=s,\qquad H_r=\operatorname{vol}_{\mathbb C}(G).
 \tag{L1}
$$
Here $\operatorname{vol}_{\mathbb C}(F)=\det_{\mathbb C}(F^\dagger F)^{1/2}$
is the full column volume. A quaternionic singular value contributes
its square. To define $G$, separate off one right quaternionic line
$S$ at the smallest singular value and the corresponding left
$(h+1)$-plane $T$ including the excess null directions. With
orthogonal domain and range decompositions,
$$
 F=\begin{pmatrix}Y&0\\0&G\end{pmatrix},
 \quad Y:S\to T,\qquad \|Y\|=s .
$$
If $s=0$ and $H_r>0$, take $S=\ker F$, $T=\ker F^\dagger$.
If $s>0$ has multiplicity, any measurable choice of one such line
and its paired image works. A deterministic quaternionic
Gram–Schmidt on projected coordinate vectors suffices. $G$ is
square and invertible wherever $H_r>0$. Outside this set the
left sides below vanish. Formula (L1) also follows by matching
the duplicate slots of A/spectral_mass §2 and P/degree.
It never divides a source coefficient by a fieldwise vacuum.

## Local data and the bound

On each positive physical link $e$ choose one of the three unit right
Lie axes $X$, with $U_e(t)=U_e\exp(tX)$, and set
$K=K_e=\exp(-\kappa d(\cdot,e))$ acting by site multiplication.
Take $\kappa>0$ sufficiently small and fixed, with periodic graph
distance to the nearer endpoint. The HS norm of each $K_e$ is
bounded and $\sum_e K_e^2\le C I$. Count the three axes as separate
marks. Restrict allowed links to those where the affected corrected
plaquettes lie in a fixed compact inner collar of the positive gauge
weight. Use a slightly larger compact inner collar for the translations.

Transport the moving $P$ by its unitary parallel transport
$W'=[P',P]W$, $W(0)=1$, along this orbit. In the initial spaces
let $F_t$ be the resulting map, i.e. $QW(t)|_{\operatorname{ran}P}$
or its adjoint. Put
$$
 a_e=\|K_e S\|_{\rm HS},\quad b_e=\|K_e T\|_{\rm HS},\quad
 d_e=\|T\,\dot F_0\,S\|,\qquad
 R_e=1+\sqrt\beta+\|G^{-1}K_e\|_{\rm HS}
                      +\|K_e G^{-1}\|_{\rm HS}.                      \tag{L2}
$$
Subspaces in products denote their projections and the inverse
is extended by zero. HS is in the complex realization.
All the other norms here are operator norms.
In particular $\sum_{e,X}(a_e^2+b_e^2)\le C$.
One may include all axes or use any fixed sublist.

There are fixed constants $C_0,C_1,C$ such that for any sufficiently
small $u>0$ define
$$
 k_u(U)=1+\#\{j:s_j(F)\in [u/C_1,C_1u]\},\quad
 A_u(U)=\sum_{\substack{e,X\ {\rm allowed}\\
              d_e^2\ge C_0 u a_e b_e R_e}} a_e^2 .
$$
Set $A_u=0$ outside the stipulated minimal-index and nonzero-$H_r$
domain. We prove
$$
 \boxed{\quad
 u^2 \int_{\{s\le u,\ |\nu|=2h\}}
                H_r\,\frac{A_u}{k_u}\,d\mu_B
               \le C z_h .
 \quad}                                                             \tag{L3}
$$
In particular if $\mathbb E_{\nu_r}[\mathbf1_{\{\sigma_r>u\}}+
\mathbf1_{\{|\nu|=2h,\ s\le u\}} A_u/k_u]\ge c>0$, then (R7)
and (L3) give $\mathbb E_{\nu_r}\sigma_r^2\ge c' u^2$.
Taking $u=(a\rho^2)^{(h+2)/2}$ is the required scale.
A fixed positive sum of eligible local weights on a bounded-annulus-count
set suffices for its contribution. No separation at $u$ or simplicity
of the first positive singular value is required.

## Locality and an opening of the actual integrand

For the proof suppress the subscript $e$ in $a_e,b_e,d_e,R_e$,
writing $a_*,b_*,d_*,R$ to distinguish the lattice spacing.
The estimates below follow from the physical Wilson gap used in
A/charged_one_sided_local_minors (3) and A/marked_locality.
For completeness on a fixed contour encircling just the positive
Wilson spectrum, conjugating the nearest-neighbor stencil by
$\exp(\kappa d(\cdot,e))$ changes its operator norm by $O(\kappa)$.
Use the resolvent identity for a uniform conjugated bound, also
with the opposite exponent. Each differentiated stencil is supported
at the two endpoints, with bounded rank and norm through order two.
Contour differentiation therefore bounds
$K^{-1}P^{(j)}K^{-1}$ in norm for $j=1,2$. Undifferentiated
projections have bounded conjugates $K^{\pm1}P K^{\mp1}$.
The generator $[P',P]$ and its derivative have the two-sided
weighted bound. Its ODE gives both bounded conjugates for $W$
and the two-sided bound on its first two derivatives, also for
the adjoint. Thus
$$
 \dot F_t=K L_t K,\qquad
 \|L_t\|+\|\dot L_t\|\le C,\qquad d_*\le C a_* b_* .                 \tag{L4}
$$
In this formula maps are extended from the initial domain and into
the initial codomain by their fixed projections. The same bounds
hold reversing the two roles. Parallel transport over an adjacent
part of the *same* orbit composes exactly. In particular compression
of the derivative at an endpoint using its own parallel transport
is unitarily equivalent to compression of $\dot F_t$ here.
The weight obeys $\|K W^{\pm1}v\|\asymp\|Kv\|$ for every vector.

Use the block notation
$$
 F_t=\begin{pmatrix}Y+A_t&B_t\\ C_t&G_t\end{pmatrix},
 \qquad Y_t=Y+A_t-B_tG_t^{-1}C_t.
$$
Whenever $|t|R$ is sufficiently small, (L4), the trace ideal
inequality and the two local inverse bounds imply
$$
 \begin{split}
 \|(G_t-G)G^{-1}\|_1+\|G^{-1}(G_t-G)\|_1&\le C |t|R,\\
 \|G_t^{-1}K\|_{\rm HS}+\|K G_t^{-1}\|_{\rm HS}&\le C R,\\
 \|G_t^{-1}C_t\|&\le C|t|R a_*,\quad
 \|B_tG_t^{-1}\|\le C|t|R b_*,\\
 \|Y_t-Y-t T\dot F_0S\|&\le C t^2 R a_* b_* .
 \end{split}                                                       \tag{L5}
$$
Indeed the first bound uses $\|K\|_{\rm HS}\le C$ on the outer
leg and the appropriate inverse HS norm on the other. The second
uses either order of the inverse perturbation. The mixed term in
the last bound uses $K G_t^{-1}K$ between two differentiated legs.
In particular the complex absolute determinant of $G_t$ is at least
$cH_r$ by the convergent trace logarithm near identity.
Subtract the hard columns multiplied by $G_t^{-1}C_t$ from the
soft column. This unipotent column operation preserves full volume.
In the resulting triangular matrix project the rows onto the hard
rows and the quaternionic line of $Y_t$. The determinant of this square projection in
absolute complex value gives the lower bound
$$
 c_h(U(t))=\operatorname{vol}_{\mathbb C}(F_t)
                    \ge c H_r(U)\,\|Y_t\|^2.                        \tag{L6}
$$
No change of index occurs inside the compact collar.
