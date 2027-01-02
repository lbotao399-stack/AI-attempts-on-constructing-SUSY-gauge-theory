# The literal noisy history failure count and the physical irregular site roster

This is an exact source-level estimate for the original
`MovingObserver/history.md` §§2–3 on the **same** positive physical
sea and normalized auxiliary draw chain. It does not assert existence
of the fitted corrected history. The required original coupling bounds,
strong-face donor and complete query hull remain explicit. There is
no independence assumption between physical gauge links or between the
selected predictors and the finer data.

## 1. A single normalized original noise kernel

Write $b=\beta_j\ge1$, $\lambda=\kappa_{\rm noise}>0$, and
$r(V)=\|1-V\|$ for a bare fundamental SU(2) chord. Given the entire
finer history and all current shared predictor outcomes, the actual
positive bond is (U_e=V_e Q_e), where

```
d probability(V_e) = c_b^{-1} exp(-lambda b r(V_e)^2/2) dHaar(V_e).
```

The conditional kernel is Haar translated by the actual selected
predictor (Q_e), not by an independently resampled one. Its prescribed
positive stiffness may vary between allowed stages; use positive lower
and finite upper bounds on the final plateau.

For SU(2) write the radial angle $0\le\varphi\le\pi$.
Then $r=2\sin(\varphi/2)\le\varphi$. On
$0\le\varphi\le b^{-1/2}\le1<\pi/2$,
$\sin\varphi\ge2\varphi/\pi$ by concavity. The Haar radial density
is $2\sin^2\varphi/\pi$, hence the true normalizer satisfies

```
c_b >= exp(-lambda/2) * (8/(3 pi^3)) b^(-3/2).
```

The right side uses the entire interval, not a formally independent
set of four link components. Integrating the numerator over the chord
event $r>\delta_0$ and using total Haar mass one gives

```
Pr(r(U_e Q_e^{-1}) > delta_0 | finer and shared predictors)
 <= (3 pi^3/8) exp(lambda/2) b^(3/2) exp(-lambda b delta_0^2/2). (1)
```

For the original moving window all the relevant (b_j) lie between
(c_b' y) and (C_b' y). Therefore the right side is at most
$C y^{3/2}\exp(-c_*y\delta_0^2)$ with
$c_*=\lambda_{\min} c_b'/2>0$. This constant does not depend on the
particular predictor or link or any physical gauge field. No Pfaffian
or extra selected-history weight is included in the conditional
positive auxiliary noise kernel.

For a deterministic list of (k) distinct physical bond-stage
tests, group by stage. Within the last drawing stage conditional on
its shared predictors, its distinct positive bond kernels are a
product. The product bound for that group is uniform conditional on
all earlier draws and its predictor outcomes. Integrate any later
unmarked kernels using their exact mass one. Continue backwards
through the listed stages, leaving the earlier indicators inside
their original conditional integral. The resulting bound is

```
Pr(all k prescribed tests fail) <=
     (C y^(3/2))^k exp(-c_* y k delta_0^2).                  (2)
```

The initial physical positive Pfaffian sea has mass one. One can
integrate (2) against it without modifying the physical gauge law.
This argument would not apply to conditioning the full history on a
future event and renormalizing it. Here the event is kept as an
indicator, not a new probability law. It also does not assume that the
selected predictors themselves are independent, or that different
failures become independent after marginalization.

## 2. Literal deterministic incidence, with one physical torus

Work at fixed selected period (d), with microscopic side
(n=d/a=L^{N-t}n_t). Let (R=L^{N-t}), and let
$T=\lfloor y^{1/8}\rfloor$. Use the original cyclic product boxes
of side at most (2T), constructed as in
ACTUAL-MOVING-CUTOFF-PARTITION. On the literal physical coarse-root
subgrid spacing is (R), including through the microscopic periodic
seam. Each native root's complete deterministic hull, anchored at its
physical embedded root, is within a box of cyclic `l_infty` radius
(C R), with $C\ge1$ an integer increased once. It includes every
input and disjoint actual child, all possible original path orders,
stationary predictor and comparison inputs, every positive test
anchor and its incident vertices, and the complete protected
repair/window queries. No canceled coefficient reduces this hull.
This is the original bounded fixed (J,L) query hull assumption,
not a replacement history.

If some input or child of an irregular root lies in a given box (I),
its embedded root lies within (CR) of (I). A failed test causing
that irregularity has its own embedded anchor within (CR) of the
root, hence within (2CR) of (I). Use the deterministic enlargement
(I^+=I+[-2CR,2CR]^4) on the single original microscopic torus.
Event labels consist of either a distinct microscopic positive face,
or a distinct physical positive bond together with its actual stage.
Different occurrences of the same label in the query hull are not
different failures. Distinct orientations at one anchor are retained.

Because $R/T\to0$, eventually $4CR+1\le T$, so a coordinate arc of
(I^+) has at most (3T+1) integer sites (the cyclic seam cannot
increase this number). The roster of microscopic positive faces has
cardinality at most (6(3T+1)^4). At each actual stage, the embedded
sites are a subgrid of the microscopic one. Counting four possible
positive bond directions therefore gives at most (4(3T+1)^4)
distinct bond tests per stage. This bound also holds if the
original root maps are translated by the fixed stage centers;
embedding is injective at every stage. Thus at the full moving depth
$D=N-t\le\gamma\log y/\log L$ the noise-test roster has size

```
M_I <= 4 (3T+1)^4 D.                                       (3)
```

There is no count of all possible physical gauge configurations here.
These are deterministic potential query labels, fixed before the
field or any predictor has been sampled.

For any one failed test its anchor is within (CR) of each root
affected by that test. In each coordinate, an interval of lifted
length (2CR) contains at most (2C+1) roots of the (R)-grid.
The same bound holds on the cyclic torus: a consecutive arc injects
into a lift if shorter than the period, and a longer interval cannot
increase the count beyond the whole root grid. This includes either
choice at a seam tie. So one failed test affects at most
((2C+1)^4) roots. Each contributes at most
$(2CR+1)^4\le(2C+1)^4R^4$ possible sites.
Consequently if the enlargement of every box has fewer than (k)
failed face tests and fewer than (k) failed noise tests, then the
full original site set $\mathcal A$ of children AND all potential
inputs of irregular roots satisfies

```
|A intersect I| <= 2 k (2C+1)^8 R^4   for every I.          (4)
```

The factor 2 in (4) is for the two distinct failure types. Both the
input and child site sets already lie in the same enlarged root hull,
so their union costs at most the single hull cardinality per root;
if bounded as two separate hulls one may replace 2 by 4 harmlessly.
Neither duplicated query appearances nor repeated input paths
multiply this site count. If a face or bond test appears at the same
spatial anchor in different roles, only genuinely distinct physical
face orientations or bond-stage labels count separately. This
incidence count does not change any numerical path coefficient or
remove a term from the original observer.

## 3. Both failure prices beat the fixed-period volume

Set delta0 = y^(-chi), k = ceil(A y^(2 chi)), and use the
original chi = alpha/64 and gamma = chi/32, with 0 < alpha <= 1.
In particular k delta0^2 >= A and k log y = o(y).
Choose A once on this plateau, independently of the box or field.

For the noise failures in the deterministic roster of size M_I, (2)
and a union over unordered k-subsets give

```
Pr(at least k distinct noise failures in I^+)
 <= exp(k log(M_I C y^(3/2)) - c_* y k delta0^2)
 <= exp(-c_* A y/2)                                        (5)
```

eventually, uniformly in the box. If M_I < k, the event is empty.
The cost of the choices of labels is at most O(k log y) by (3);
it is not multiplied by the four-volume yet.

For microscopic face failures use the actual face-only donor
E_m[Z_{D_0}] <= P_N with a polynomial P_N and the entire deterministic
enlarged face roster as D_0. Since delta0 > 64 tau eventually,
k distinct failed faces contribute at least k delta0^2/2 to the
exponent of this one positive face weight:

```
Pr(at least k distinct face failures in I^+)
 <= P_N exp(-(99/200) z k delta0^2).                        (6)
```

There is **no** face combinatorial union cost in (6), and no extra
factor of the weak charged envelope F_N or a new sea normalization.
The face and noise events need not be independent. The original
bare slope z/y tends to 9/11 and log(1/a)/y tends to 3pi^2/11.
Put K=4pi^2/11 and c_f=(99/200)(9/22). Eventually
log(1/a)<=Ky and z>=(9/22)y. Choose A large enough that

```
(c_* / 2) A >= 7 K,
(c_f / 2) A >= 7 K.
```

The face polynomial satisfies log P_N <= c_f A y/2 eventually.
Then (5) and (6) are each at most exp(-7Ky), hence at most a^7.
There are no more than n^4 microscopic boxes. Only **now** take the
union over all boxes: the total probability of failure of either
count anywhere is bounded by 2(d/a)^4 a^7 = 2 d^4 a^3 <= a at late
fixed d. This is the physical four-volume price for the actual count
event G_geom.

Moreover k <= (A+1)y^(2chi), R <= y^gamma for y>=1. Equation (4)
then gives the fully explicit deterministic per-box site budget

```
|A intersect I| <= 2(A+1)(2C+1)^8 y^(2chi+4gamma).          (7)
```

Insert (7) into the actual cutoff and small-ball estimate of
Concentration §2, with the same original hot-trace event H_1 and
full marked-row proxy. The coefficient of the ordinary
localized contribution is at most a constant times
y^(2chi+4gamma-alpha/8)=y^(-6chi+4gamma).
No restriction to regular cells is made on the vectors.
The separate hot-trace/proxy event still uses the original actual
one-sea marked inverse source. Equations (5)–(7) provide a quantitative
link from the deterministic query roster and chronological
normalized-noise law to the literal original irregular-site input of
MovingObserver. They do not themselves supply that marked source,
an admissible complete corrected fitted history, or a physical gap.

This is an analytical proof conditional on the original physical bank,
its actual bounded complete query hull and stage-coupling law, and the
original face-only tilted estimate. The accompanying finite exact
incidence test only checks the combinatorial constants and periodic
seams; it is not a physical sampling experiment or Lean replay.

## Replay and original pins

* Original MovingObserver/history.md blob
  c26dbc421d62d55680b444919292767dfb3888b2 §§1–3.
* Original MovingObserver/tilt.md blob
  41c95fb57c71ef04db01ec7f7464f1463e13109c §1.
* Run `python check_irregular_history_incidence.py` in this directory.
  The independent exact diagnostic confirms 20,880 cyclic axis
  root counts, 295 enlarged boxes, 100 four-dimensional site unions
  and 5,501 seam-incident roots. A separate finite rational model with
  genuinely history-dependent shared predictors reproduces the
  consecutive conditional-product inequality: joint probability
  1151/30000 <= 4/25, while the marginal-independent product would
  be 7511/240000. It illustrates why only the uniform conditional
  bound is legitimate and does not claim this toy law is the physical
  Haar law.
