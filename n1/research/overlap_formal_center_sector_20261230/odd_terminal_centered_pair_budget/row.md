# One absolute row for the final pairing

This estimate uses the **smooth odd reference ball** of
Odd/bands §§1–3. It imposes no spectral gap elsewhere.
Fix $s=s_*$, $n=n_s$, $V=n^4$, $M=L^{J-s}$. Use the
rank-four representative with integral lift of Pfaffian
one and the actual constant-curvature field $Q$ of
F/anchors §2, in Odd/bands notation. Its corrected
plaquette chords are at most $\pi/n^2$. Vary each link
within $n^{-4}$ of its assigned value, transporting
representatives and spectators together. After the
original delay all these fields are good since
$\pi/n^2+4n^{-4}<\tau_s/2$ and $n\ge4\tau_0^{-1/2}$.
The repair is inactive. This ball may use nontrivial
holonomies and large wrap links.

## 1. Inputs and the regular inverse

Use the unshifted occupied projection $P=P_M(U)$ and the
orthogonal projection $P'$ onto
$(1+C_s)\operatorname{ran}P$, $C_s=(1-P)G_sP$. Write
$\mathcal D=P_-+\Gamma P'$. Use the following inputs of
Odd/bands (6)–(9) on this ball.

1. $\mathcal D$ has exactly one mismatching quaternionic
   line, and its next singular value is at least $c/n$,
   uniformly in width. Use both this gap and the uniform
   site estimates of Odd/bands for the residual Gram bound
   below. No gap for the physical integral is needed.
2. The regular occupied space is a graph $Y:R_+\to R_-$
   with $Z_\pm$ the chiral zero spaces and
   $R_\pm=\operatorname{ran}P_\pm\ominus Z_\pm$. Extend
   $Y$ by zero. Put $F=\operatorname{pr}_{R_+\oplus Z_-}$.
   The site Euclidean row and column bounds of $Y$ and
   absolute row and column bounds of $P,1-P$ are uniform.
3. The undressed free symbol $d(p)=P_-+\Gamma P_M(p)$
   has a common strip and, off zero, inverse satisfying
   $\|d^{-1}(p)\|\le C/|p|$ on the real centered cube.
   Use A/bands (3)–(5) and the lower bound on $d_M$
   in Odd/bands §1. In particular the inverse has
   derivatives of order $a$ bounded by $C_a |p|^{-1-a}$
   by differentiating the inverse.

The new estimate is, in the maximum of absolute matrix
row and column sums denoted by $\|\cdot\|_{\rm abs}$,
$$
  \|\mathcal D^+\|_{\rm abs}+\|Y\|_{\rm abs}
       + n\|\Pi_{\ker\mathcal D}\|_{\rm abs}\le C_L n .             \tag{9}
$$
Here $+$ on a matrix is the Moore–Penrose inverse.
The graph is $P_-\mathcal D^+ P_+$ on the regular part,
including zero extensions. On a mixed block with
occupied vector $(c,s)$ this entry is $s/c$, and on
matching and mismatching pure lines it is zero.
An operator norm times the square root of the dimension
would lose $n^2$ in this estimate.

## 2. Ordered transport of a truncated free inverse

Use $\mathcal V$ for transport of each Fourier displacement
by **one fixed coordinate order**, on the full cover using
the link field in the ball and the four AP signs. Use this
same order also for products of symbols. Include all images
when periodizing. In the absolute matrix norm,
$$
   \mathcal D=\mathcal V(d)+O_L(n^{-2}).                           \tag{10}
$$
Indeed the compatible signs disappear from an adjoint face
and each swap costs $O(n^{-2})$. Reordering the original
single-lattice paths costs at most their squared lengths
times this amount, summable by the common strip.
The transported free involution squares to one up to
$O(n^{-2})$ by the same argument. Its sign correction
costs that order by the inverse square root series.
At bare width use the fixed-gap Wilson resolvent
construction of Odd/bands §2. For the displacement the
two absolute sums of $C_s$ cost $O_L(n^{-2})$ by
Odd/bands §3. The projection to the new graph changes
by that amount in the same norm by the graph formula
and Neumann series. These arguments apply also to
$\mathcal D^\dagger$ with symbol $d^\dagger$, either
directly or by reordering reversed paths.

For a smooth bump $\chi$ equal to one on a neighborhood
of zero and supported inside the cube put
$$
  T=\mathcal V((1-\chi(Rp))d^{-1}(p)),\qquad
  H=\mathcal V(\chi(Rp)1),\qquad 2\le R\le n .
$$
Use a dyadic $R$. The absolute Fourier sums before
transport for the symbol of $T$ are $\le C R$, or
$\le C R^2$ with one length weight. To see this,
decompose into dyadic annuli at radii $r$ down to
$c/R$ plus a fixed outer piece. On an annulus the
coefficient at $a\in\mathbb Z^4$ is bounded by
$C_N r^3(1+r|a|)^{-N}$ by scaling and integration
by parts. Sum with zero and one moment, then over
the annuli. For $H$ the bound is
$C_N R^{-4}(1+|a|/R)^{-N}$. Thus even after folding
to the torus its largest absolute entry is $O(R^{-4})$
and its absolute row sum $O(1)$, so every row has
Euclidean norm $\le C R^{-2}$.

Crucially, for a displacement $a$ of $T$ followed by a
displacement $b$ of $d$, the path to their sum needs
only $|a|_1|b|_1$ swaps. Within each axis reverse steps
cancel exactly. There is no independent sorting of the
long first path. The AP signs are unchanged. Hence by
(10), the one-moment bound and the common strip for $d$,
$$
   T\mathcal D=1-H-E,\qquad
   \|E\|_{\rm abs}\le C_L(R+R^2)n^{-2}.                            \tag{11}
$$
The transport of the symbol product on the right uses
the same full Fourier series, never a principal-image
projection. Choosing $R\asymp_L n$ with small fixed ratio
ensures $\|E\|_{\rm abs}\le1/2$ for all sufficiently large
$n$ at fixed $L$.

If $\mathcal D u=0$, then $(1-E)u=Hu$ gives
$\|u\|_\infty\le C_L n^{-2}\|u\|_2$. The kernel has
dimension two, so its projector has bounded absolute
matrix sums by Cauchy–Schwarz. Repeat for the adjoint.
Now multiply (11) on the right by $\mathcal D^+$ to get
$$
  (1-E)\mathcal D^+=T(1-\Pi_{\ker\mathcal D^\dagger})
                              +H\mathcal D^+ .
$$
Every row of $H\mathcal D^+$ has Euclidean norm
$\le C R^{-2} n/c$, hence absolute sum $\le C_L n$
since the dimension is $12n^4$. Invert $1-E$ and repeat
with the adjoint for the columns. This proves (9).

## 3. Which covariance enters the terminal test

Let $\Omega_F$ be the oriented filled wedge on $F$ and
$\mathcal U=\bigwedge(1+Y)$. At real links use the
adapted signed test of Odd/normalization §2 selecting
precisely $\langle\Omega_F|$ on the left. It is fixed
under right multiplication by $\mathcal U$ since
$Y^\dagger F=0$. Conjugate a particle creation and a
hole removal of $E_P$ by $\mathcal U^{-1}(\cdot)\mathcal U$.
On one-particle arguments the changes are $1-Y$ on a
creation and $1+Y^\dagger$ on a removal. Retain the
original $1-P,P$ at birth. By input 2 each transformed
letter has norm $\le G$ as a Fock operator, $G\ge1$
fixed independently of width and side. We use the
original margin $h_*>G$ of Odd/normalization §2.

Denote the resulting ordered two-letter contractions
against $\Omega_F$ by $K_{ab}$, with $a,b$ complete
signed coordinates. Equal types have zero contraction.
For a creation then a removal the coefficient is a
matrix entry of
$$
 P(1+Y)F(1-Y)(1-P)=P(F+Y)(1-P).
$$
Here $FY=0$, $YF=Y$, $Y^2=0$. Reversing the order
negates the entry by the original orthogonal projections
and conjugation, also for repeated coordinates. Thus $K$
is skew. By (9), $F=P_+-\Pi_{Z_+}+\Pi_{Z_-}$ and the
original projection sums, put
$$
    B=\max_a\sum_b|K_{ab}|\le C_L n .                              \tag{12}
$$
The explicit product avoids an extra power of $n$ from
the two conjugations.

For each occurrence of an exterior monomial allow an
extra real unit vector $\nu_i$ on all its letters and
replace cross contractions by
$\langle\nu_i,\nu_j\rangle K_{ab}$. Their ordered Wick sum
on any sublist has absolute value at most $G^{\#\text{letters}}$.
Indeed use the enlarged one-particle space with occupied
projection $F\otimes1$ and tensor the transformed arguments
with those unit vectors. Wick's formula follows by commuting
the operators to the filled bra or ket in this basis.
The Fock norm of the product gives the bound with every
ordering sign intact. It does not sum absolute values
over all pairings. The bound allows repeated signed
coordinates across vertices.

## 4. Keeping the slot moment inside the contraction sum

This refinement will remove the $(1+b_s)^2$ loss of a
uniform slot-incidence estimate. Set $b=b_s$ and
$$
  v(r)=(1+r)^{-2}e^{-r/(3(1+b))},\qquad
  \mathcal M(A)=\sup_i\sum_o\sup_j v(d(o,j))|A_{ij}| .
$$
Here $o$ ranges over sites, $j$ includes internal indices,
and $d$ is the periodic maximum distance of sites.
At this stop $(1+b)^2\le n$ after the original delay.
We claim
$$
                  \mathcal M(K)\le C_L n .                         \tag{12a}
$$
The elementary rules are
$\mathcal M(AB)\le\|A\|_{\rm abs}\mathcal M(B)$ and
$\mathcal M(B)\le 2880(1+b)^2\|B\|_{\rm abs}$, using
the shell sum of (13). Right multiplication by a matrix
dominated by a summable translation envelope costs its
envelope sum times a fixed internal dimension. Indeed
expand the upper bound in displacements $z$ from the
column, take the supremum for each $z$, then shift $o$
by the same displacement. This proof does not move a
gauge argument in the coefficient itself.

Use the **right** version
$\mathcal D\widetilde T=1-\widetilde H-\widetilde E$
of (11), obtained by the adjoint construction. The
following bounds hold with $r=d(i,j)$.
$$
 |\widetilde T_{ij}|\le C_L(1+r)^{-3},\qquad
 |\widetilde H_{ij}|\le C_L n^{-4},\qquad
 \mathcal M(\widetilde E)\le C_L .                                 \tag{12b}
$$
For the first, sum the dyadic coefficient bound of §2
on either side of frequency $(1+r)^{-1}$. Non-nearest
periodic images contribute $O_L(n^{-3})$, by the same
bound with $N>6$ and frequencies $\ge c_L/n$.
For the error split off the product of the remainder
in (10) with $\widetilde T$. Its absolute matrix norm
is $O_L(n^{-1})$, so its $\mathcal M$ is bounded.
For the sorting error the mixed swap estimate multiplies
the inverse coefficient at displacement $a$ by
$C n^{-2}|a|_1$ and convolves with the first absolute
moment of the free symbol coefficients. This gives
$C_L n^{-2}(1+r)^{-2}$ pointwise. In detail the weighted
inverse coefficients have bound $C(1+|a|)^{-2}$ with a
summable tail $C_N R^{-2}(1+|a|/R)^{-N}$ for $|a|\ge R$
(by the annulus bound with one more power of decay).
Their folded envelope is $C_L(1+r)^{-2}$, preserved
up to a constant by the exponential convolution since
$1+r\le(1+d(i,k))(1+d(k,j))$.

For the $\mathcal M$ of a distance envelope
$(1+d(i,j))^{-a}$, $a=2,3$, put $l=d(i,o)$.
Either $d(i,j)\ge l/2$ or $d(o,j)\ge l/2$. Bound the
weighted supremum by
$2^a(1+l)^{-a}+v(l/2)$ and sum over $o$.
The cost is $O(n^{4-a}+(1+b)^2)$, giving
$\mathcal M(\widetilde T)\le C_L n$ and proving (12b).
Also $\mathcal M(\widetilde H)\le C_L$.

Apply
$$
 \mathcal D^+=(1-\Pi_{\ker\mathcal D})\widetilde T+
             \mathcal D^+(\widetilde H+\widetilde E).
$$
By (9) and the product rule this gives
$\mathcal M(\mathcal D^+)\le C_L n$. Use the chiral
block formula for $Y$, and for $F$ the elementary estimate
from its bounded absolute matrix norm. On the left the
birth projection costs just its absolute row sum. On the
right it is bounded by an exponential envelope plus an
absolute matrix error $O_L(n^{-2})$ as in (10), so the
error costs at most $O_L(n^{-1}(1+b)^2)$. Apply these
bounds also to the adjoint block, using the same proof
with $\mathcal D^\dagger$. This proves (12a) for both
orientations of the skew contractions.
