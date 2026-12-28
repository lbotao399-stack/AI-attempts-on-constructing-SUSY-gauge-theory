# An exponentially local divergence formula for the nonabelian overlap density

A global index comparison does not by itself provide a local current. We construct the current by transporting the **diagonal** of the negative spectral projector in each refinement of [Common index](common_index.md). The number of crossing child sites grows as the inverse cube of the mesh. The key summability gain is that an individual real traced flow, after subtracting its flat value, is quadratic in a small local curvature. All statements are at a fixed physical cutoff, with constants uniform in the lattice periods. They concern ordinary gauge backgrounds and the given overlap, with no infinite-volume limit of the gauge integral assumed.

## 1. Result

Let $R$ be any one unitary color block on a periodic rectangular mesh as in [Common index section 1](common_index.md#1-statement-and-a-choice-of-collar). It suffices here that $\|1-R(P)\|_{\rm op}\le1/60$ for every face. Use the extension of that note in $U(\dim R)$, with the same ordering of directions and flattening $\xi$. It is exactly the block of its simultaneous construction if that construction is used, since projection to a block commutes with (3) there. In particular this applies to [Winding](winding.md). Set
$$
       \nu_R(x)=-\tfrac12\operatorname{tr}\operatorname{sign}(H_R)_{xx},
       \quad (\operatorname{div}J)(x)=\sum_\mu
                       (J_\mu(x)-J_\mu(x-\hat\mu)).
$$

**Theorem.** There is a real, gauge-invariant link field $J_R$ such that exactly
$$
                \nu_R(x)=q_R(K_x)+(\operatorname{div} J_R)(x).                \tag{1}
$$
Here $K_x=x+[0,1]^4$ uses the lower corner. The current is covariant under translations, including changes of the cut representatives by spin signs. It is smooth on a neighborhood of the given band. It has approximations using only links at graph distance $\le r$ from the output edge with uniform error $\le C_j e^{-m r}$ also after any $j$ fixed unit link derivatives. Equivalently the construction below gives a convergent series with that bound on the tail of terms of range greater than $r$. Derivatives may use repeated or distinct links. Constants can depend on the representation, $\xi$ and $j$, independent of the periods, and $m>0$ can be fixed for all finite $j$. With $N_{\min}$ the shortest period one can arrange
$$
      |J_R(e)|\le C e^{-m N_{\min}}
                    +C\sum_p e^{-m\,\mathrm{dist}(p,e)}
                                         \|1-R(P_p)\|_{\rm op}^2 .           \tag{2}
$$
The first term allows dependence on winding paths. Each summand of the construction on a sufficiently small contractible patch is independent of the placement of cuts. No inverse lattice divergence or axial gauge fixing of the physical measure enters (1).

Consequently **every** cancellation in (3) of [Winding](winding.md#1-the-criterion) gives the local identity
$$
                  \sum_R a_R\nu_R(x)=\operatorname{div}
                                               \left(\sum_R a_R J_R\right)(x).
                                                                            \tag{3}
$$
The actual site densities need not cancel pointwise. The right hand side is available as an improvement of the physical Ward current, as explained in [the axial source application](axial_ward.md).

## 2. A finite transport of site traces

Use the smooth cubical connection and the meshes of [Common index section 4](common_index.md#4-gap-preserving-moves-and-the-signed-density-limit). Group one round into four directional trisections. In round $l\ge0$ before a split every edge length lies in $[h/3,h]$ with $h=3^{-l}$. There are at most $3^4 h^{-4}$ child sites per original cell. Every grid carries the original spin signs continued on wrapping edges. At each split use the path **from the old kernel plus spectators to the new kernel**, the reverse of the paths in that note. Label old sites by the child at the initial endpoint of each subdivided positive edge. Thus when the child shift on column vectors is
$$
             \begin{pmatrix}0&I&0\\0&0&I\\T&0&0\end{pmatrix}
             =\begin{pmatrix}0&I&0\\0&0&I\\I&0&0\end{pmatrix}
                                                   \operatorname{diag}(T,I,I)
$$
the first slot is the lower endpoint. A translation of the initial coordinate lattice respects this labelling. Slot identifications in arbitrary frames are the products of the two short child-edge transports including the spin signs, so the slot operations have bounded hopping range and are covariant. Choose a fixed piecewise smooth rotation in $SO(3)$ for every split. Denote the resulting child-space Hermitian path by $H(t)$, $0\le t\le1$. Its norm is $\le32$, its gap $\ge2/5$, and $\dot H$ is bounded on each path segment. These constants also apply with an arbitrarily small relaxation of the original chord bound, since the final curvature estimates have strict slack before $1/40$. At the old endpoint the spectator kernels are precisely $\Gamma$, not the intermediate transverse Wilson kernels.

Let $P=(I-\operatorname{sign}H)/2$, $K=[\dot P,P]$. The diagonal trace density is $\operatorname{tr} P_{xx}-2\dim R$. Since $P\dot P P=0$, $\dot P=[K,P]$. Thus, on the child grid,
$$
      \partial_t\operatorname{tr}P_{xx}=\sum_y j_{xy}(t),\quad
      j_{xy}=\operatorname{tr}(K_{xy}P_{yx}-P_{xy}K_{yx})
                   =2\operatorname{Re}\operatorname{tr}(K_{xy}P_{yx}).       \tag{4}
$$
This is real and antisymmetric. Every displayed site contraction is invariant under link frame changes. For the finite transport subtract the value of $j$ on trivial color links with the same mesh and signs. The integrated subtraction has zero site divergence. Indeed at both endpoints all free diagonal densities vanish by the Fourier spin trace, and each spectator also has zero density. No such pointwise assertion is needed at intermediate $t$.

Assign a child site to the original cell whose half-open coordinate ranges contain it, using the discrete lower corner on a boundary. Denote this assignment by $\pi$. Sum (4) over the sites assigned to each original cell and integrate. The two endpoint totals are exactly its old and new density sums: each old site is retained in its own cell and all spectators start with zero density. This difference is the divergence of an original-link current. Explicitly, for each ordered pair $x,y$ route half the subtracted integral on an oriented shortest coordinate path from $\pi x$ to $\pi y$, with the usual edge traversal signs. Take the empty path in the same cell. One may average over shortest coordinate orders and tied displacements. This preserves translations and the route has the requisite endpoint divergences by antisymmetry. We denote that current by $I_{l,d}$ for split $d$. With the sign of (1) the desired current is
$$
                            J_R=-\sum_{l\ge0}\sum_{d=1}^4 I_{l,d}.            \tag{5}
$$
To justify (5) it is essential to bound the crossing contributions. A volume bound alone would lose a factor $1/h$.

## 3. Uniform locality at one split

On the child mesh, entries of $H,\dot H$ are finite sums of products of bounded length in the fine links and their adjoints, with uniformly bounded coefficients, range and number per row. This includes the old parent transport, the slot rotations conjugated into the actual child frames and the linear interpolation of Hermitian kernels. The statement holds as a formula in **independent** child link variables before restricting to the cubical construction. A product of up to a fixed number of link derivatives has uniformly bounded operator norm by the same finite row and column counts. The estimate holds also for directional derivatives along arrays of unit-bounded link tangents.

Expand
$$
       P=\tfrac12 I-\frac{H}{64}\sum_{n=0}^\infty
               c_n(1-H^2/32^2)^n,\qquad c_n=4^{-n}\binom{2n}n\le1 .
$$
On the supported path the base of the power has norm at most $\rho=1-(2/(5\cdot32))^2<1$. The estimates that follow may use a fixed slightly larger $\rho<1$, for example by requiring just gap $1/5$ and norm $\le 33$ for auxiliary interpolations near flat links. In a derivative of total order $b$ at most $b$ powers lose their norm bounds. The number of differentiated terms grows only polynomially in $n$, by the product rule. Hence the term has norm bounded by $C_b(1+n)^{c_b}\rho^n$ after any such derivatives, including one path derivative. The estimate uses norms of powers as operators. Taking absolute values of coefficients of individual Wilson paths would not justify it.

Expand (4) by these convergent series, including the identity terms. Group by total power index $k$ over the fixed number of factors. The number of choices is polynomial in $1+k$. Let $j^{[k]}_{xy}$ denote the grouped term. It is zero unless $x,y$ are at child graph distance at most $C_0(k+1)$ and is a function only of the fine links in such a ball about $x$, enlarging $C_0$ if necessary. Its derivatives satisfy
$$
                  |D^b j^{[k]}_{xy}|\le C_b(1+k)^{c_b}\rho^k.                 \tag{6}
$$
The site trace contributes at most the single fiber dimension in the block estimates. Each term is gauge invariant. The antisymmetrization, or the real part in (4), is taken including at each fixed $k$.

There is a vanishing first derivative at trivial color. Indeed the child link formula is invariant under simultaneous unitary conjugation, and also under complex conjugation of all color links. For the latter use $\mathrm{spinJ}\,\bar\gamma_\mu\,\mathrm{spinJ}^{-1}=\gamma_\mu$ and the corresponding identity for $\Gamma$, with real slot rotations, cut signs and real coefficients in the series, and use the real part of the trace. At identity the linear form in **one** unitary link tangent is therefore an invariant real linear functional on $\mathfrak u(\dim R)$, a multiple of $-i\operatorname{tr}$ by commutators. Complex conjugation reverses this trace functional, so it is zero. This proves vanishing even for a complex block carrying an abelian charge. Equivalently for a traceless tangent conjugation alone suffices. No transformation of the physical fermions under complex conjugation is being postulated.

## 4. Gain at a fine scale, including link derivatives

Here $D^b$ denotes derivatives in the **original** links. The following uniform facts about the cubical construction will be used.

1. In cell frames every fine transport uses only edges of a bounded neighborhood of its original cell and has bounded original-link derivatives of each fixed order. In particular no factor proportional to the diameter of the original torus is needed to choose frames. Use the slab frames of (3) of Common index on each closed cell, with endpoint identifications when changing cells. Choose at each fine vertex a frame of one incident cell by a fixed coordinate convention. On a shared boundary the changes of frame are the slab transition maps restricted to that boundary, composed at most a bounded number of times. The gluing makes products independent of the particular intermediate cells. All these assertions follow by the four finite stages of matrix multiplication, principal logs on a fixed small band, exponentials and the ODE for parallel transport on segments of length at most one. Successive differentiation of the integral equation of this ODE gives bounded derivatives because every cell potential and every transition has uniformly bounded derivatives. These bounds use compactness of the finite cell data and the strict slack in the band. The choice of frame does not change (4).
2. In such frames a fine plaquette holonomy $P_f$ satisfies
$$
       \|1-P_f\|\le C h^2 D_{\rm loc},\qquad
                      \|D^b(1-P_f)\|\le C_b h^2\quad(b\ge1),                 \tag{7}
$$
where $D_{\rm loc}$ is the largest original face chord on a fixed enlargement of its cell. The first bound is the rectangle sweep and the operator recurrence in Common index applied inside that cell. The recurrence bounds its curvature by $C D_{\rm loc}$, since it starts with those same chords. For derivatives, differentiate the rectangle variation integral, which has two integrations over intervals of length $\le h$ and only bounded derivatives on every factor, as in item 1. Fine rectangles meeting a cell boundary can use the common restriction on that boundary. These arguments use the same four interpolations for every $h$.

We claim, writing $j^{[k]}(1)$ for the term at trivial links with the same spin signs,
$$
 |D^b(j^{[k]}_{xy}-j^{[k]}_{xy}(1))|
             \le C_b h^4 (1+k)^{c_b}\rho^k .                               \tag{8}
$$
Exponents $c_b$ and constants may increase from line to line. If $(1+k)h\ge\delta$ for a fixed small $\delta>0$, use (6) and item 1, absorbing $1\le\delta^{-4}(1+k)^4 h^4$. The substitution of fine links into (6) has uniform array derivative bounds by item 1. It costs at most another polynomial if restricted to the ball of that term.

Otherwise take a box in the lift containing the determining ball of the term, of diameter $C_1(1+k)$ in child units. Fix $\delta$ small enough that this box is contractible on the torus and disjoint from its nontrivial translates. The spin signs there are removable by frame changes. Use tree transport from a corner in fixed coordinate order to frame the fine links in the box. Each remaining edge in these frames is a product of conjugates of at most $C_2(1+k)^2$ fine plaquettes or inverses, with paths of polynomial length. Indeed compare the two coordinate paths plus the chosen edge by interchanging adjacent perpendicular steps, canceling inverse steps, all inside the box. Thus for any such framed fine edge $U_f'$,
$$
 \|1-U_f'\|\le C(1+k)^2 h^2 D_{\rm loc},\qquad
 \|D^b(1-U_f')\|\le C_b(1+k)^{c_b}h^2\quad(b\ge1).                           \tag{9}
$$
Now $D_{\rm loc}$ uses the largest original chord needed in that enlarged box. In differentiating the products, undifferentiated factors are unitary. Each conjugated plaquette minus one retains (7) even if the derivatives hit the transports in the conjugation, by using the difference inside the conjugation. Each fixed number of product differentiations costs only a polynomial in the path lengths. This proves (9) for repeated derivatives as well.

These estimates make all the links in the determining ball uniformly close to identity if $\delta$ is sufficiently small. Complete them outside the ball by identity, in the trivial spin lift there. For the auxiliary operator bounds one may use periodic free signs everywhere outside too. The coefficient under consideration has no path using any changed link or sign outside its determining ball. At identity the paths of section 2 still have the indicated gap with these signs since the copy proof only uses the commutators. The finite-stencil operator Lipschitz bound on $H(t)$ therefore keeps gap at least $1/5$ and norm at most $33$ during the interpolation $U_f'(u)=\exp(u\log U_f')$, $0\le u\le1$, for all entries in this ball, decreasing $\delta$ once. This completion is for estimating a finite-range polynomial, not a cutting of the physical connection.

Taylor expand the grouped coefficient in those Lie-algebra link arguments at identity with integral remainder of second order. Section 3 removes the linear term. The Hessian and all derivatives of any fixed order needed in this remainder obey (6) on the auxiliary interpolation. The two explicit arguments of the Hessian are arrays $\log U_f'$. Each contributes $h^2$ times a polynomial in $1+k$ by (9), even when differentiated in original links. All other arguments from the chain rule have the same bounds or are uniformly bounded up to powers of $1+k$. This proves (8). Moreover for $b=0$ in the small-box case its right hand side can be multiplied by $D_{\rm loc}^2$. The derivation used termwise frame invariance. A global, smoothly chosen gauge for the links on a periodic lattice is unnecessary.

## 5. Counting the crossings and taking the limit

Fix a directed original edge $e$ and total index $k$. For any pair routed through $e$, its first cell lies within $C(1+k)$ original steps of $e$. If the two endpoints have different assigned cells, the first fine site must be within $C(1+k)$ **child** steps of some boundary of its own original cell. The statement holds also for cells adjacent across a periodic seam, since a short child path connecting distinct cells crosses a boundary. For each of at most $C(1+k)^4$ possible first cells this costs at most $C(1+k)h^{-3}$ child sites by the four face strip bounds, also when the strip fills the whole cell. The number of possible partners per site is at most $C(1+k)^4$. The route multiplicity costs at most another polynomial, including ties. Consequently at each edge the part of $I_{l,d}$ of index $k$, after any fixed $b$ link derivatives, is bounded by
$$
                        C_b h(1+k)^{c_b}\rho^k.                             \tag{10}
$$
It depends only on original edges within $C(1+k)$ of $e$. In the small-box case with $b=0$, use also the squared largest face chord from that neighborhood. If a determining box could wrap, its index satisfies $C(1+k)h\ge N_{\min}$. The corresponding tail of (10) is exponentially small in $N_{\min}$. For the remaining terms in the proof of (8) where $(1+k)h\ge\delta$ but no wrapping is needed, the same quadratic chord estimate can be obtained as follows.

Keep a lifted box of child diameter $C_1(1+k)$ whenever it fits without wrapping, using a smaller constant fraction of $N_{\min}$ to allow all coordinate paths. The tree calculation (9) holds on it also for large $(1+k)h$. If $C(1+k)^2 h^2 D_{\rm loc}$ is smaller than the fixed gap tolerance, the Taylor argument for $b=0$ applies unaltered. Otherwise $1\le C'(1+k)^4 h^4 D_{\rm loc}^2$ and (6) alone gives the required bound. This proves the additional squared chord factor in every nonwrapping case at a possible polynomial cost. Replace the local maximum by the sum of squares on the indicated neighborhood and sum the exponential tails in $k$. Together with $\sum_l 3^{-l}<\infty$ this proves (2).

Equation (10) proves absolute convergence of (5) in every stated derivative norm. Truncation in $k$ gives the asserted finite-neighborhood approximations by the same convergent sum in $l$. Exponential rate can be chosen smaller than $-\log\rho$ divided by twice the fixed range constant, so all fixed derivative polynomials are absorbed. The operations are translation covariant with the chosen coordinate order. Any placement of a given system of cuts differing by site sign changes gives exactly the same traced flows. If shorter periods or a particular routing convention distinguish a global tie, that contribution is already in the exponentially small winding tail.

Finally sum the old-to-new differences in (4) through finitely many rounds. The grouped fine density tends cell by cell to $q_R(K_x)$ by [Common index (5)](common_index.md#4-gap-preserving-moves-and-the-signed-density-limit). The series converges by (10), and the sign in (5) converts new minus old to old minus new. This proves (1). Equation (3) follows from cancellation of the cell density on a single common connection. No pointwise polynomial identification of the overlap sign with a Chern form was assumed.
