# Literal moving-observer cyclic partition and bounded-overlap cutoff constants

Li Botao, project owner; OpenAI Codex U07/formal lane, 2 January 2027 UTC.
Use the actual ordinary all-AP four-dimensional torus and original
MovingObserver/concentration.md §2, MovingData.lean fields fix, overlap,
commute. The original cutoffs are one on their own boxes, zero at
graph distance at least T, with discrete Lipschitz constant 1/T.
This supplies an explicit admissible cutoff family with finite geometry
and constants. The actual weighted overlap locality C0,C2 is the
original source bound on the admitted Wilson collar, NOT a physical
spectral gap; no fitted-history or probability theorem is inferred.
No U1 score is claimed.

## 1. Exact cyclic boxes and the original cutoff

Let n≥T, T≥1 integers denote the original microscopic torus side
and localization length. Write q=floor(n/T)≥1 and r=n−qT<T.
The actual large-cutoff sequence has n≥2T eventually; the edge
case q=1 is a single whole-coordinate interval of length n∈[T,2T),
so its one four-dimensional box and constant chi=1 give K=1,
commutator zero. There is no need for n<T on this physical schedule.
On each cyclic coordinate, partition the canonical coordinate set
0,...,n−1 into the q consecutive intervals

    I_j={jT,...,(j+1)T−1}  (0≤j<q−1),
    I_(q−1)={(q−1)T,...,n−1}.

The final interval has T+r sites. Every interval has length
between T and 2T−1, and assignment to it is explicitly
min(floor(x/T),q−1). Cartesian products give the genuine
four-dimensional partition of actual periodic physical sites into
q^4 boxes. All spin/color coordinates of a site use one box.

For a box I and site x let d(x,I)=min_{y∈I} d_graph(x,y), with the
true periodic nearest-neighbor lattice graph distance. This is the
sum of the four independently minimized cyclic-coordinate distances
to the component intervals. Use multiplication by

    chi_I(x)=max(0,1−d(x,I)/T).

This is real scalar multiplication in the original physical
spin/color frame, with no gauge-dependent choice, no boundary seam
modification, and no spin/color rank projection. It equals one on its
own box and vanishes at graph distance ≥T. The triangle inequality
gives |d(x,I)−d(y,I)|≤d_graph(x,y), so

    0≤chi_I≤1,
    |chi_I(x)−chi_I(y)|≤min(1,d_graph(x,y)/T).                (1)

In particular the original Data.fix property is literal pointwise
identity at own box, and the discrete gradient bound is exactly 1/T.

## 2. Uniform overlap and pairwise cutoff difference

If chi_I(x)>0 then on each axis the interval of I meets the cyclic
arc of radius T−1 about that coordinate of x. For q≥2 this arc
contains exactly 2T−1 sites (strictly less than n). For q=1 the
single interval already meets the bound, irrespective of wrapping. This arc meets at most THREE of the consecutive
cyclic partition intervals: if at least four distinct intervals met
it in order, it would fully contain the two intervening intervals,
each of length ≥T, as well as one point of each end interval. This
would contradict its length 2T−1. The statement also holds when
the arc crosses the periodic seam; cut the cyclic order at the
initial endpoint of the arc. If q≤3, the same bound is immediate.
If the arc enters an interval twice because it wraps the local
partition origin, it does not meet that interval twice as a
distinct interval; ≥4 distinctly met intervals still give the
two fully contained intervening intervals.

Thus at most 3^4=81 boxes have nonzero chi at a specified actual site.
For any field v in the original physical finite counting norm,

    sum_I ||chi_I v||² = sum_x ||v(x)||² sum_I chi_I(x)²
                     ≤ 81 ||v||².                         (2)

This pays the original cutoff overlap field K with K=81, independent
of n, T, gauge field or vector, including a vector supported on a
rough site.

For any two sites x,y at most 162 cutoffs are nonzero at either site,
so all other cutoff differences are zero. From (1),

    sum_I |chi_I(x)−chi_I(y)|²
       ≤162 min(1,d_graph(x,y)²/T²)
       ≤162 d_graph(x,y)²/T².                              (3)

This is a joint sum over cutoffs at the same pair, not an individual
estimate subsequently multiplied by the number of boxes.

## 3. Exact whole-space commutator with the actual original overlap

On the original admitted gauge collar let D_xy denote the actual
physical half-overlap matrix block from fine site y to fine site x,
with all four AP transition signs. Its block operator norm
w_xy=||D_xy|| is nonnegative; these are not random independent
weights. Use the original uniform locality constants in the
physical counting norm:

    C0 ≥ sup_x sum_y w_xy,
    C2 ≥ sup_y sum_x w_xy d_graph(x,y)².

Such fixed constants are the original overlap locality estimate
from the gapped auxiliary Wilson kernel H0, not a spectral bound
on the physical D. No inverse of D or restriction to low vectors
is made in this commutator argument. Matrix color/spin dimension
is fixed (all 4 spin × 3 adjoint color coordinates at each site,
not a scalar coordinate restriction), so entrywise exponential
locality also supplies block constants by its true finite dimension
factor. Sitewise unitary gauge/spin frame transports conjugate the
block as U_x D_xy U_y^*, preserving w_xy; scalar chi commutes with
every such transport. The actual all-AP seam factors therefore
remain inside D_xy and have their original unit norm.

For any v, the exact block commutator is

    [D,chi_I]v(x) = sum_y D_xy (chi_I(y)−chi_I(x)) v(y).

Triangle and weighted Cauchy give

    ||[D,chi_I]v(x)||²
      ≤ (sum_y w_xy) *
        sum_y w_xy |chi_I(y)−chi_I(x)|² ||v(y)||².

This inequality holds also if a row is identically zero. Sum first
over all cutoffs and x, insert (3), and then sum over x at each
fixed y using the actual column second moment C2. The result is

    sum_I ||D(chi_I v)−chi_I Dv||²
       ≤ (162 C0 C2 / T²) ||v||².                          (4)

Thus the original MovingData.commute field is furnished by
J=162 C0 C2/T², on the same actual local D and whole field space.
There is no factor q^4 or n^4 from the partition count, and no
pointwise cutoff mass assumption on v. All original local
geometric cutoffs intertwine gauge frame changes because they
are scalar physical site multipliers. The AP signs in D enter
only the actual unitary-transport block norm; they are not
erased from the source matrix.

## 4. Explicit actual uniform row and weighted-column locality constants

The needed C0,C2 follow concretely from the actual original half-overlap
sign series on the admitted Wilson collar. Write H for its actual
selfadjoint Wilson kernel (nearest-neighbor shifts in the original
all-AP bundle, including on-site terms), S=1−H²/256 for its actual
slack, and q0=1023/1024. The original admitted collar estimate is
||S||op≤q0. Consequently the C*-operator norm and selfadjointness give

    ||H||² = ||H²|| ≤ 256 (1+q0).

Take H_* =16 sqrt(1+q0) as a sufficient fixed norm bound. The sharper
known Wilson bound is not needed. These estimates concern the
auxiliary Wilson kernel defining the overlap; they do not assert
any positive lower bound for a physical spectrum or Hamiltonian.

The actual signCoeff k is nonnegative and at most 1
(the original ratio (k+1/2)/(k+1) is in [0,1]). The actual
operator-norm convergent polarity series is

    polarity(H) = (H/16) sum_{k≥0} signCoeff(k) S^k,
    D=(1+chir·polarity(H))/2.

H has microscopic graph propagation ≤1, so S^k has propagation ≤2k
and H S^k has propagation ≤1+2k. This propagation statement means
an actual ordered product of the finite-range physical blocks is
zero if the minimal graph distance of the endpoints exceeds its
length bound; periodic/AP winding changes no such implication.
The chirality is on-site of norm one. Projection to one site's
twelve-component block on either side is a contraction. Thus for
sites x,y with d=d_graph(x,y), and d≥1, every term k with
1+2k<d gives zero block and

    ||D_xy|| ≤ C q0^(ceil((d−1)/2)),
    C = H_* / [32(1−q0)].

For d=0, the original identity part adds at most 1/2 and the same
geometric series can be bounded starting from k=0. Set r0=sqrt(q0)
in (0,1). Both cases are bounded pointwise by

    w_xy ≤ (1/2) 1_(x=y) + C r0^(d−1).                      (5)

This is the actual half-overlap D block estimate, including its
original normalization 1/2; we did not replace the operator with
an inverse, a doubled model, or a different numerical regulator.

Fix either x or y. Each original periodic site yields exactly one
integer lift relative to it by choosing the shortest signed
displacement in each coordinate (fix either sign at an even-period
tie). This is an injection into Z^4, since adding the integer
displacement modulo n recovers the physical site. The lifted
l1 norm is exactly the true periodic graph distance in (5).
Therefore the finite row sum and the finite column weighted
second moment are bounded by the corresponding absolute sums over
Z^4. For 0<r<1 their ordinary geometric generating function is

    F(r)=sum_{z∈Z⁴} r^||z||_1 = ((1+r)/(1−r))⁴.

The second distance moment is (r d/dr)^2 F(r) (absolute geometric
convergence at every smaller radius). Direct differentiation gives

    (r d/dr)^2 F(r)
       = F(r) · 8r(1+8r+r²)/(1−r²)².

Inserting into (5), explicit uniform choices are

    C0 = 1/2 + C r0^-1 F(r0),
    C2 = C F(r0) · 8(1+8r0+r0²)/(1−q0)².                   (6)

The identity block contributes zero to C2. These are fixed finite
constants, independent of n, T, the actual admitted gauge field,
the cutoff index N and the vector, with no smallness assertion.
As the cutoff goes to zero on the original schedule T→∞, (4) and
(6) therefore give the genuine original whole-space commutator
price J=162 C0 C2/T². This is a uniform deterministic local operator
estimate; no physical mass gap, gauge-field concentration, or
family-independent actual fitted history is needed for it.

Together with the exact own-box fiber F, the previous strict
geometric ball/face count (native Ball queued) and the original
rough small-ball estimate supply the deterministic localization
parts of the moving observer. The hot-trace row tilt, actual
irregular-site count, path/gauge comparison and whole selected
history probability remain separate genuine source requirements.
The exact finite diagnostic checks cyclic interval counts, cutoffs,
Lipschitz and joint square bound; it is not the physical probability
estimate and not a strict Lean replay.
