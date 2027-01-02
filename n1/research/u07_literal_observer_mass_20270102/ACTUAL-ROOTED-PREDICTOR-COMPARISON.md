# Actual rooted minimum and straight connector comparison on a regular moving window

This supplies the local numerical step of original MovingObserver
History §1 by checking the precise original §7.1 rooted objective and
bond minimum (November donor commit
6ca21d98b4022263fd7f2a3de5b5913b8495ee02, pp. 36–38). It is a
deterministic estimate on the same original regular raw-link
history. No fitted history existence, new predictor distribution or
global choice of a smooth gauge is asserted.

## 1. Complete local axial comparison, with the actual root gauge fixed

Use the original SU(2) fundamental chord r(U) = ||1-U||_op. In this
representation it equals the original normalized Hilbert-Schmidt
chord, since (U-1)*(U-1) = r(U)^2 1 in dimension two. Thus the
original cost s(U)=r(U)^2/2 and the original bi-invariant triangle
inequality hold with exactly the prescribed chord, not a new norm.

For the actual §7.1 centered patch D_y take a common lifted
integer cube about Ly. Its stipulated side is (2J+6)L rounded up
to odd. Thus its coordinate radius is A=(J+3)L and number of
sites p0=(2A+1)^4. If a smaller permitted patch is used, these are
upper bounds. Work on a sufficiently late lifted regular window
as in ACTUAL-RAW-MOVING-QUERY-HULL. Every elementary positive
plaquette of the required patch and all adjacent comparison
patches has raw chord <= b. Negative plaquette orientations
have the same chord by inverse and conjugation invariance.

Fix any one coordinate order sigma and let H_x^sigma be the
literal actual axial root-to-x transport U(gamma_(Ly,x)^sigma).
At the root H_(Ly)^sigma=1. For a unit edge x->z in the patch,
compare H_x^sigma U_(x,z) with H_z^sigma by moving that final
unit step past the later coordinate runs of the fixed order.
There are at most 3A adjacent exchanges; any opposite step in
the same coordinate is an exact cancellation. For a negative
unit edge the same argument uses the inverse link. Every
exchanged elementary plaquette remains in the rectangle
between root, x and z, hence inside the complete patch.
Each exchange costs at most b by bi-invariance, so

```
r(H_x^sigma U_(x,z) (H_z^sigma)^(-1)) <= 3 A b.             (1)
```

This avoids sorting a general three-leg loop by arbitrary
signed permutations, which might leave the patch. For any
coordinate-order path from x to x' inside D_y, its length is
at most 8A; multiply the adjusted elementary edge transports in
order and telescope the internal H's. It follows for every
original order pi, every x,x' and every original axial order sigma:

```
r(H_x^sigma U(gamma_(x,x')^pi) (H_x'^sigma)^(-1))
       <= 24 A^2 b = K_J L^2 b,   K_J=24(J+3)^2.            (2)
```

This proves the bound for **all** original root-loop tests
before the minimizing branch is selected. In a regular
moving window where b -> 0 at fixed (J,L), it makes these
tests strictly below the original identity threshold delta_F.
It is not sufficient to check only the finally selected frame.

## 2. The exact normalized rooted minimum and its actual bond sample

Original §7.1 p. 37 uses the rooted frame h_(Ly)=1 and

```
F_y(h;U) = p0^(-2) sum_(x,x' in D_y) av_(pi in S4)
                 s(h_x U(gamma_(x,x')^pi) h_x'^(-1)).
```

The path order average is exactly uniform over all 24 orders,
with reverse paths paired. Thus each prescribed ordered comparison
has coefficient 1/(24 p0^2); even coincident paths have distinct
labels. Testing by the actual axial trial H^sigma and using (2)
gives F_y(H;U) <= (K_J L^2 b)^2/2. Whenever the original
all-loop test selects its minimizing branch, the minimizer
h satisfies the same upper bound by minimality. Take its
specific comparison x=Ly, x'=u, pi=sigma.
The root is h_(Ly)=1, so this summand is exactly
s(H_u^sigma h_u^(-1)). Nonnegativity of every other summand gives

```
r(h_u (H_u^sigma)^(-1))
 <= sqrt(24) p0 K_J L^2 b
 <= F_J L^6 b,
 F_J = sqrt(24) (2J+7)^4 K_J .                             (3)
```

This uses the truly fixed root and positive weight of that
actual comparison. It cannot be deduced solely from pairwise
comparison without a root. The actual theorem from §8.7
supplies uniqueness and analyticity on the small-loop branch;
we use only its original minimizer and minimality inequality.
If an axial sample is selected instead, it is itself a rooted
axial order tau among the original eligible records. Comparison
of H^sigma and H^tau is by at most 6A^2 adjacent exchanges
of distinct coordinate runs, each inside the root-to-u box.
This is <= K_J L^2 b, and hence also (3). No new sampling
choice is imposed, and no arbitrary independent value is
selected at an overlapping physical site.

For a positive coarse bond b0=(y,y+e_i), define the literal
straight fine connector Q^0 = U([Ly,L(y+e_i)]). Original §7.1
makes the exact physical sample

```
X_x = h_(y,x) U([x,x+Le_i]) h_(y+e_i,x+Le_i)^(-1).
```

Here x ranges over the original smoothing support at y.
The two axial trial frames (one at each root) can use the
same fixed coordinate order sigma. Translate one to the
other by moving the length-L connector past the transverse
runs of the root-to-x path. The longitudinal run needs no
plaquette, other than exact same-axis cancellations. This
ordered rectangle comparison costs at most 3 A L elementary
plaquettes, all inside the union of the original two complete
neighboring patches and their protected strip. Hence the
sample with trial axial frames differs from Q^0 by
<= 3 A L b. For the actual selected frames, invariant
triangle inequality and (3) therefore give every original
sample the bound

```
r(X_x (Q^0)^(-1)) <= C_X(J) L^6 b,
 C_X(J) = 2 F_J + 3(J+3).                                  (4)
```

All terms in the actual bond objective use the nonnegative
original smoothing w(x-Ly), the J-fold convolution of
uniform probabilities on a centered L-block. Their sum is
one. Minimize the actual cost sum_x w(x-Ly)s(X_x Q^(-1)).
Testing with Q^0 gives an objective <= (C_X L^6 b)^2/2,
which falls strictly below the original positive threshold
delta_Q eventually on the same window. For the actual
minimizer Q, pointwise triangle inequality through X_x,
followed by the weighted L2 triangle inequality, gives

```
r(Q (Q^0)^(-1))
 <= (sum_x w r(Q X_x^(-1))^2)^(1/2)
      + (sum_x w r(X_x (Q^0)^(-1))^2)^(1/2)
 <= 2 C_X(J) L^6 b.                                       (5)
```

For the original sampled branch each sample already satisfies
(4), stronger than (5). Reverse bonds use the inverse of
the same full selected physical Q as stipulated by §7.1.
No repeated or translated sampling is used.

## 3. Raw coarse noise and the actual face recurrence

On a regular root require the actual block-discrepancy
predicate r(V_(b0) Q_(b0)^(-1)) <= delta0 for every required
positive coarse bond; the complete raw query hull contains
all these tests. From (5) the actual raw coarse edge differs
from its true straight fine connector by

```
r(V_(b0) (Q^0)^(-1)) <= 2 C_X(J) L^6 b + delta0.           (6)
```

Use the four literal coarse positive or reversed sides of a
coarse plaquette and replace by their corresponding straight
fine connectors. There are exactly four terms in the invariant
triangle bound, with reversals preserving the chord. The
remaining lifted boundary is precisely the L by L elementary
fine square. Tiling the square and telescoping the common
internal edge transports expresses its boundary as a product
of L^2 conjugated elementary plaquettes in a definite order.
Its chord is <= L^2 b. These rectangles lie inside the
protected original query stencil. Thus on the same raw
physical history

```
b_next <= C_J L^6 b + 4 delta0,
 C_J = 8 C_X(J) + 1.                                       (7)
```

All constants here depend only on J before L is chosen.
They are deliberately loose and may be absorbed by the
original choice of sufficiently large odd allowed L
(a power of 3) with C_J L^6+4 <= L^8. The same C_J controls
(6) after increasing once if necessary. Starting with
b_0 <= delta0 in the actual finest microscopic regular
window, inductively for j=0,...,N-t

```
b_j <= L^(8j) delta0,
and the step j -> j+1 connector <= L^(8(j+1)) delta0.
```

This follows because delta0 <= L^(8j)delta0, so the additive
four-discrepancy term is paid once at that step, not by
resampling independent histories. With the original
delta0=y^-chi, R=L^(N-t)<=y^(chi/32) and delta=y^(-chi/2),
the largest right side is <= y^(-3chi/4) <= delta.
In particular the small-loop and bond threshold assumptions
used above hold for all these actual finite patches
simultaneously for sufficiently late y at fixed J,L:
K_J L^2 delta < delta_F,
(C_X L^6 delta)^2/2 < delta_Q.

The original Repair §§1–3 identity neighborhoods then apply
to the required raw fine/coarse plaquettes. The raw-tree
compatible argument in Integrand §1 agrees with the raw
fine link wherever the repair is inactive and the original
relative clipped argument is inside the identity radius:
the actual Repair(3) bound is C_L(delta+delta0) -> 0.
No equality of repaired and raw links outside these complete
regular queries is asserted. This supplies the regular-step
numerical predicate of MovingObserver History and the raw
path replacement input of Angle, not an unconditional
probability that the selected construction exists.

## 4. Exact donor and scope

The original source is November §7.1 pp. 36–38 and §8.7.
Its normalized chord, rooted objective, 24 order weights,
smooth probability w, actual sample X, minimizing-or-sampled
bond, shared physical site/bond tags, and normalized
conditional Haar noise law are used directly. The original
moving geometry donor is MovingObserver/history.md blob
c26dbc421d62d55680b444919292767dfb3888b2 §1.
Actual physical local repair and raw-tree pins:
675aca93ccc4f06c717cfcd21657901feff34368 and
dc0a6858fefc82611ae90ddf0666941a96b87f26. These are analytic
original source statements on the same regular admitted
bank. This proof neither assumes a physical overlap gap
nor supplies the missing global actual fitted-history,
marked inverse tilt, fixed-level operator map or U07 native
ledger. No score transition is claimed.

Independent exact finite diagnostic: run
`python check_rooted_predictor.py`. It evaluates 4,020
noncommuting rational unit-quaternion elementary faces
on a small lifted rectangular patch, 156 signed actual
root-adjusted edges, 200 actual ordered patch pairs and
200 root-to-root straight-connector sample comparisons.
It uses site-frame rotations and exact ordered link products
and does not find a numerical minimizer. It also checks 56
exact normalized root-sample and pre-L power inequalities
using the squared constants. The diagnostic is not the
physical predictor law or a universal proof of the
minimizer's properties; (1)–(7) use the exact donor's
rooting, minimization and positive normalized weights.
