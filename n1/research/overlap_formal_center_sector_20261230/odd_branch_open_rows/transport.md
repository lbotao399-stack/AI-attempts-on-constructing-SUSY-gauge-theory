# A quantitative local expansion for each open row

Throughout, $\Delta>0$ bounds the two corrected fundamental
plaquette chords, the straight fine to coarse link discrepancy,
$|e^{\zeta/2}-1|$ and the stationary graph in the norm below.
The original A hierarchy permits $\Delta\le c_1 L^{-200}$.
For the estimates here it suffices that
$\Delta\le c L^{-23}$ with $L$ large and a sufficiently small
absolute $c$. This slack concerns the kernel estimate alone.
It does not enlarge the allowed domain of a gauge step.

## 1. Fixed data and norms

Use the actual compatible links of [branches](branches.md) at
fixed raw arguments and tags. No distributional smallness enters.
Use the cell offsets, free symbols, and maps of [inverse](inverse.md).
An endpoint in either lattice is embedded in the fine lattice,
coarse endpoints at roots. A term retains the full connected
paths, including every reciprocal factor and path compared to a
direct path. Let $D$ be the fine length including the straight
segment and the coarse edge for each coarse hop, charging stationary
labels by their connected lengths. It can be increased by fixed
multipliers as in A/curvature 32–54. For $j=0,1,2,3,4$ write
$\|K\|_j$ for the larger of the two matrix sums of absolute
operator norms of individual spin-color terms with weights
$$
                     e^{a D}(1+D/L)^j .                              \tag{8}
$$
Use the supremum of each term on its domain **inside** the sums.
For terms with a continuous index take the integral of this
bound. The choice of rate $0<a\le c'/L^2$ may be decreased
at fixed $L$ to fit the stationary rows. A concatenation takes
the sum of its lengths, making each norm submultiplicative.
Use the displayed term decompositions throughout. There is no
assertion for an arbitrary splitting of cancellations. The
estimate for the stationary graph $C$ is required in $\|\cdot\|_2$
only. In this section the independent arguments are the two
compatible link arrays. The stencils and guards used to obtain
them from the physical variables are accounted for in branches.

All free symbols being lifted act trivially on color, including
the square root used below. Their spin and offset matrices commute
with the color path weights. Perform these groupings in kernel
construction, before attaching tests or incoming weights.

Let $\mathcal V$ insert a coordinate path between the actual
lifted endpoints of each free convolution coefficient, with
the adjoint parallel transport and the four AP signs. Use a
reverse-symmetric choice or the coordinate-order average.
A block with cell displacement $z$ has path length
$\le C L(1+|z|_1)$. Keep the displacement, offset, and actual
path until the last absolute sum. For products keep the
concatenation and subtract the direct transport for the total
displacement, with the free coefficients still multiplied in
order. A coarse hop can first be replaced by its straight
segment, at cost at most $2\Delta$. Swapping two neighboring
fine steps costs at most $2\Delta$ in the adjoint, also on
inverse edges by conjugation. Opposite steps cancel.
For a total fine length $d$ the difference is bounded by
$C\Delta(1+d)^2$ times the product of the free block norms.
Only the paths in the difference are read. The filling proves
the estimate and does not supply a hidden test. This gives
$$
 \|\mathcal V(D_1)\mathcal V(D_2)-\mathcal V(D_1 D_2)\|_j
 \le C_j\Delta L^2
 \sum_{i=0}^{j+2} d_{1,i}\,d_{2,j+2-i},\qquad j\le2,                \tag{9}
$$
where $d_{k,i}$ denotes an upper bound on the absolute free
coefficient sums at moment $i$, allowing a fixed larger
exponential rate for the extra direct path. Use
$(1+(d_1+d_2)/L)^{j+2}$ and the binomial expansion.
The same proof works for any fixed number of factors with the
moment shared among them. It also compares individual paths
before summing into a free coefficient. In (9) one sums the
direct products into the free convolution **before** expanding
the remaining difference. This is a finite grouping per pair
of paths and an absolutely convergent convolution. Only a
fixed number of these grouping stages will be used.

## 2. Width-independent budgets

Here are the absolute sums in (9) including both endpoint
orders. All implicit leading constants are independent of
$M,L,n$, of the flux and of the histories.

* The individual free projection coefficients have bounded
  sums at moments 0 through 4. Use A/bands §2 on the individual
  lattice before putting offsets into cells. A full fine row
  sums over fine sites once. A coarse hop of length $m$ costs
  $O(Lm)$ fine units. The free maps $A_F,A_G$ and their
  reflected adjoints have sums $\le CL^{3/2}$ at those moments
  since the four-box probabilities sum to one per root and to
  $L^{-4}$ per fine site. Their paths have length $\le8(L-1)$.
  Consequently $W_0$ has the same bound. Each product in
  [inverse (1)](inverse.md) at $B=1$ contains at most one such
  rectangular factor.
* At a common ordinary positive length rate on each lattice,
  the interacting projection differs from its transported
  symbol by $O(\Delta)$ in these sums with the path choice
  of that lattice. For $M>1$, multiply the transported
  involution by itself. Subtract the transported identity by
  grouping the free convolution, using (9) in that lattice's
  own units. The binomial expansion of the inverse square
  root converges with a geometric majorant. Multiply by the
  original transported involution and take half the sum with
  identity. For $M=1$ take a fixed contour separating the
  positive and negative intervals of the free Hermitian
  Wilson operator. Its resolvent has bounded exponential
  Fourier sums by the free gap and a common strip. The lifted
  resolvent times the actual Wilson matrix minus spectral
  parameter differs from identity by $O(\Delta)$ by the
  same grouping. Correct by a Neumann series and integrate
  the contour to get the actual positive projection. The
  spectral interval separation also follows from A09's
  corrected Wilson collar. Replacing coarse paths by fine
  paths and using the common direct choice now costs at most
  $C\Delta L^2$ in (8) at moments through two. The free
  sums have all the required extra moments. For $A_F,A_G$
  the corresponding replacement cost is $C\Delta L^{7/2}$,
  including the wave factor by its separate bound.
* In cell coordinates $W_0$ is bounded in **operator** norm
  on a fixed strip independent of $L$. The Fourier alias
  transforms at complex $p$ acquire diagonal factors
  $e^{\pm\operatorname{Im}p\cdot r/L}$ of bounded norm.
  For the projection use its free strip, for the column
  the square sum of the $t_l$ bounds of inverse §3.
  Thus Cauchy gives a uniform first derivative bound.
  The real inverse bound of inverse §2 implies by a Neumann
  series that $D_0=W_0^{-1}$ is analytic with norm $CL$
  on a strip of width $c/L$. This is where linearization
  avoids squaring the conditioning loss.
* A free cell symbol bounded by $D_*$ on that last strip
  has coefficient sums at moment $j$ bounded by
  $C_j D_* L^{4+j}$. Indeed fix a single row. Plancherel on
  the 16 shifted tori at imaginary coordinates $\pm c'/L$
  bounds the square sum over $z$ and all column offsets
  with weight $e^{2c'|z|_1/L}$ by $C D_*^2$. The row has
  fixed spin-color size. There are at most $CL^4$ column
  offsets. Cauchy–Schwarz on offsets and displacements uses
  $\sum_z e^{-c'|z|_1/L}(1+|z|_1)^{2j}\le C_j L^{4+2j}$.
  The same proof applies to columns. Choosing the rate in
  (8) small pays for all fixed direct paths. In particular
  the inverse has sums $C_j L^{5+j}$.

## 3. Defect, inverse and single raw ends

Take the graph cap $\|C\|_2\le\Delta$. Products from (1) and
the first two items, expanding the graph perturbation as
a separate factor, give
$$
          \|W-\mathcal V W_0\|_2\le C\Delta L^{7/2}.                 \tag{10}
$$
For example the discrepancy of a projection costs $\Delta L^2$
and its neighboring rectangular factor $L^{3/2}$. Sorting
the remaining undressed product uses (9) and the bounded
moments of the individual lattice sums. The same reasoning
gives (10) for each of $A_F,A_G H$ in place of $W$.
Set $D=\mathcal V D_0$ for the next formulas, distinct from
length in (8). On either endpoint order,
$$
 \begin{split}
 \mathcal E &= W D-1,\\
 \|\mathcal E\|_2
    &\le C\Delta\left(L^{7/2}L^7+L^2 L^{3/2} L^9\right)
       \le C\Delta L^{25/2} \le 1/2,\\
 W^{-1}&=D\sum_{m\ge0}(-\mathcal E)^m,\qquad
           \|W^{-1}-D\|_2\le C\Delta L^{39/2}.                      \tag{11}
 \end{split}
$$
The second cost is (9) with all four moments available on
the free product. In particular no four-moment stationary
smallness has been used. The matrix is square even if the two
occupied ranks are unknown. A right inverse on the finite
lattice therefore suffices. Equations (1)–(2) now give the
required rank equality. This reasoning does not lift a scalar
rank formula across topologically inequivalent links.

The operator bound also retains the power $CL$. On the real free
torus let $Q=(b^2 L^2-D_0^\dagger D_0)^{1/2}$ with fixed $b$
larger than twice the strip bound for $D_0/L$. Its power
series using the reflected continuation has norm $CL$ on
the same strip. By (9) at $j=0$, the two products
$D^\dagger D+(\mathcal V Q)^\dagger\mathcal V Q$ differ from
$b^2 L^2$ times identity by at most
$C\Delta L^{2+5+7}$ in both matrix sums. Positivity gives
$\|D\|_{\rm op}\le CL$, and (11) bounds the correction by
$C\Delta L^{39/2}$. Hence both real Gram minima are at
least $cL^{-2}$. In particular the one quaternionically
oriented determinant of A/determinant (4) is positive on
this compression. The physical odd empty coefficient still
vanishes.

Extract $K,T$ as blocks in (11). Multiply by the actual
remaining factors in (3), including the **full** $B$ on the
hole end. For either end the inverse error costs at most
$C\Delta L^{39/2}L^{3/2}$ in (8). An error in a remaining
factor costs at most $C L^7\Delta L^{7/2}$, including the
extra $C$ in $B$. For the free product use (9), at cost
$C\Delta L^{25/2}$. Sum its direct part as the complete
free end (7). With the corresponding orientation on each side,
$$
 \boxed{\ \|E_*-\mathcal V E_{*,0}\|_2\le C\Delta L^{21},\qquad
             \|\mathcal M\|_2+\|1-\mathcal M\|_2\le C L^{17/2}.\ }   \tag{12}
$$
The second assertion just uses $CL^7$ for the inverse rows.
The same estimates hold on the continued wave disk, with the
real adjoints interpreted as in inverse §1. In particular (12)
is an estimate before application to any raw argument. It has
used neither a fine input projection on the argument nor a sum
over marked coefficients.

For a fine endpoint $x$ with parent $\pi x$ and a coarse endpoint
$y$, let $l=d(\pi x,y)$ in the periodic maximum distance.
Then $1+l\le 2(1+D/L)$ in the notation of (8). Using (7)
and $\Delta\le cL^{-23}$ now yields the needed bound
$$
 \boxed{\ \sup_x\sum_{y,\alpha}
 e^{a D_\alpha}(1+l)^2
 \sup\|E_{*,\alpha}(x,y)\|
        \le C L^{-3/2}.\ }                                         \tag{13}
$$
The sum at fixed coarse site is at most $CL^{5/2}$ by the
$L^4$ offsets for the free part and the second endpoint
bound in (12). Here $\alpha$ denotes an individual recorded
kernel term. The direct free part is grouped per displacement
and offset, with its path averages. The remainder retains
each comparison, each short or winding path, stationary label
and each ordered inverse term. The two moments in (13) may be
taken **before** periodizing by using the path length in
(8). See [branches](branches.md) for the rate after inserting
the local argument stencils.

## 4. Compatibility with the original Gram expansion

One can instead retain A/curvature's two Gram resolvents as
the kernel labels. To check the power directly, in (9) use
the original smaller strip $c/L^2$ and rate $a\le c'/L^3$.
Each free inverse Gram at spectral parameter zero has operator
bound $CL^2$ there by inverse §2 and the fixed first derivative
of the Gram symbols. The last item of §2 now gives
$CL^{8+2j}$ for its sums, since the square root of the offset
count is $O(L^2)$ and that of the displacement count $O(L^4)$.
Each free Gram uses at most two rectangular factors and has
sums $CL^3$ in all four moments. The replacement difference
is $C\Delta L^5$ in moment two by the same multiplication as
(10). Thus the two product defects are bounded by
$C\Delta(L^5 L^{12}+L^2 L^3 L^{16})\le C\Delta L^{21}$ and
the inverse errors by $C\Delta L^{33}$. For the open end
$\Pi R^\natural Z^{-1}$ followed or preceded by the remaining
factors of (3), $Z=R\Pi R^\natural$, the total of the ordinary
factors is $O(L^3)$ in the undressed sums. Expanding a graph
factor separately and applying (9) to the undressed product
as above gives an error $\le C\Delta L^{36}$. This also fits
(13) at the **original** $c_1 L^{-200}$ cap. This second
calculation permits retaining the inverse grouping used for
the unmarked comparison. Neither calculation estimates an
arbitrary decomposition of that inverse into independent
absolute monomials before its free convolutions have been
combined. For this original grouping the contraction budget
$C L^{12+3}$ suffices in place of $C L^{17/2}$ in (12).

## 5. Endpoint-only variant of the graph hypothesis

If a fixed implementation certifies the cap only in the norm
of A/inherited with $(1+d(\pi x,\pi y))^2$ at the endpoints,
use exactly that submultiplicative weight in (10)–(13), with
the same exponential in the full length. A coarse endpoint
is its own parent. Every estimate without a stationary factor
has just been proved with the larger length moment, up to a
factor four. In (10) separate the terms containing $C$ *before*
any grouping by (9). They cost $C'\Delta L^{3/2}$ by direct
multiplication in the endpoint norm. In (11) they occur only
in $W-\mathcal V W_0$ and its products, and in (12) only in
these products and the left factor $B$. They never require
a sorting estimate on a graph term. Thus (13) still holds.
The stronger conclusion counting two full length moments
on every stationary label requires (15) in that stronger
norm. Both versions allow smaller exponential rates at
fixed $L$.
