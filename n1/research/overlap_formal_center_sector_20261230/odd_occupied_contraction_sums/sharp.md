# Why an order-one contraction allowance would fail

This tests the genuine kernel on the odd backgrounds. The
analytic continuation in [symbol](symbol.md) included $p=0$
for precisely the following use. It does **not** insert a
periodic spin mode into the physical four-AP torus.

## 1. Test an entire row or column

Let $m=(1,0,0,0)$ be the first nonprincipal alias at $p=0$.
The one-axis Wilson graph has
$\|X_1(q)\|=|\cot(q_1/2)|$ at $q=(q_1,0,0,0)$.
For the smooth band at every $M$ one has uniformly
$$
 \|X_M(2\pi m/L)\|=L/\pi+O(1).
$$
Indeed in A/bands (2) the principal contribution on the
axis is $h_M(q/M)^8\cot(q_1/(2M))/M$ with
$h_M(q/M)=1+O(q_1^2)$ uniformly. The other aliases are bounded
by the summable cone estimate there. The chiral Clifford block
has singular values equal to the vector length on the real
axis. In particular a unit vector realizing that norm exists
in either adjoint direction.

Fix a fine row at offset $r$ in any cell. Apply the lower-left
block of the free cover matrix to the field with value
$e^{2\pi i m\cdot s/L}v$ at every input offset $s$ in every
cell. Take $v$ a plus unit spinor and a real unit adjoint
color. The output is $e^{2\pi i m\cdot r/L}X_m v$ by
the direct $p=0$ solve following (2). The $L^2$ from a
constant-modulus alias vector in orthonormal coordinates
is canceled by $L^{-2}$ on returning to a fixed offset.
The complement gives its negative in this block, and subtracting
half the identity does not affect it. For the column test
use the adjoint with the opposite spin and the same alias.

For the actual fields use a single canonical coordinate
path per cover displacement in the direct term. At a fixed
physical row, for each displacement $|z|_\infty<n/3$ undo
its color transport and AP sign in the chosen input value.
There is at most one such image at each physical site of
coarse period $n$. Complete the test arbitrarily with norm
at most one. The returned spin value for every short image
is exactly the free one in the test. For longer images the
error is bounded by twice the tail of (6), including any
cancellation between images. Averaged direct transports
can first be replaced by that canonical choice, at additional
cost $C\epsilon L^3$ by the same swap estimate as (9) with
two moments of (6). This is within (11). A different array
of test values may be used for each row. Taking adjoints
gives the other order without any simultaneous choice of
gauge on the torus.

Consequently the unweighted sum of actual block norms,
at each fixed fine row or fixed fine column, is at least
$$
 L/\pi-C-C L e^{-c n}-C(\epsilon L^6+\sigma L^4)                     \tag{13}
$$
for $\mathcal M,\ 1-\mathcal M,\ \mathcal M-I/2$.
The bound holds on any of the actual compatible caps at
the original hierarchy. It is a lower bound for every
positive expansion envelope dominating these entries.
A fixed spin-color block size converts it to a lower
bound for the maximum full coordinate sum up to a fixed
constant. No assumption about the sign of a physical
integral was made.

## 2. The incoming projection does not remove this cost

On intact data let $K$ be the first inverse row from
Transfer. Then $PK=K$ and $K A_F B$ is identity on
$\mathrm{ran}P$. Hence $\mathcal M^2=\mathcal M$ with
range $B\,\mathrm{ran}P$. This is an oblique projection,
unrelated to inverting the plus map. For the special case
$P_1=P$ the ordered projected block is
$$
 D_P=P\mathcal M(1-P)
       =(1-C)\mathcal M(1+C)-P.                                     \tag{14}
$$
Indeed $C=(1-P)CP$ gives $C^2=0$ and $1-C=B^{-1}$.
The conjugated projection has range $\mathrm{ran}P$, fixes
that range and acts on $1-P$ as $P\mathcal M(1-P)$.
The reverse contraction is $-D_P$. In particular the
simple replacement by $\mathcal M-P$ for this projected
block is valid exactly at zero graph. Conversely if it
were valid, $\mathcal M=P+D_P$ would have image in
$\mathrm{ran}P$, forcing $C=0$. See `Projection.lean`.
Thus on a coincident-reference chart subtract at most
$C'+C' L(2\sigma+\sigma^2)$ from (13) by the ordinary
projection sums and (11). Even the incoming projected
kernel needs an allowance of order $L$.

Such charts occur in **every** rank-four class. At the
microscopic step ($M=1$, graph zero) take e.g. the
smooth Cartan field of F/anchors §2 with the shifted
cuts, and its straight products between fine roots for the
coarse field, as in Rows/sharp §2. A face has corrected
angle at most $\pi/(Ln)^2$ on the fine side and $\pi/n^2$
on the coarse side for the indicated zero-one or signed
unit lifts. For a different bounded integral lift multiply
by its largest absolute entry. All fixed stencil exchanges
and the corresponding predictor discrepancies are
$O_L(n^{-2})$. A local tree gauge makes the comparison
logs that small on each fixed stencil. For sufficiently
large admitted side these fields lie inside the physical
support and the regular tests. The independent and compatible
repairs and auxiliary clipping leave the fine field unchanged.
Thus $P_1=P$. At fixed physical $d$ one can simply take
$J$ large since $n=n_0 d L^{J-1}$ grows exponentially
and the running thresholds decay subexponentially.
The proof needs neither a minimal-index certificate for
that particular field nor a lower bound for its probability.
This evaluates the genuine projected kernel even if the
startup expansion carries no incident projected slot of
this type.

## 3. Scope of sharpness

The example tests precisely the two-sided absolute budget
before matching. It would be inconsistent to replace the
compatible contractions by an orthogonal vacuum covariance
of norm one or discard the nonprincipal diagonal. A localized
word may use only a subblock or have a signed cancellation.
The bound therefore forces no large physical response, no
particular fitted letter weight, and no lower bound on any
summed coefficient.
