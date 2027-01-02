# Separate coarse connector and microscopic swap errors in the whole raw moving path

This is a numerical strengthening of the original MovingObserver
Angle §§1–2 on the **same original regular moving history**, using
ACTUAL-ROOTED-PREDICTOR-COMPARISON and ACTUAL-RAW-MOVING-QUERY-HULL.
The physical positive sea, its actual joint tilted-source moment,
and actual fitted family remain the original premises. No support
condition on a low vector and no physical mass gap is assumed.

## 1. Literal transport order and both physical errors

Let m=J-1, L odd on the original last constant plateau, t the
moving stop, D=N-t and R=L^D. At each stage s of a single actual
raw path occurrence from a root at t to its fine endpoint at N,
the literal coordinate-ordered segment has native length
d_s <= 2m(L-1). Preserve each stage endpoint, tail label and
coordinate-order label. Its original ordered transport acts on
the four spin and three adjoint-color coordinates, with the
literal antiperiodic signs. On the regular query hull the
compatible raw-column link is exactly the original raw link,
by the identity comparison in ACTUAL-ROOTED-PREDICTOR-COMPARISON
§3. Thus we may use the actual raw coarse link on that same
path occurrence, not an independently sampled predictor or a
different auxiliary field.

Use the two distinct original deterministic smallness bounds

```
delta0 = y^(-chi),   Delta = y^(-3chi/4).
```

Every actual finest microscopic positive face in the regular
root hull has fundamental chord <= delta0 by the original
regularity test. Every required coarser positive edge differs
from its true straight path of L finer raw edges by fundamental
chord <= Delta by the full original rooted predictor/minimum
and actual noise discrepancy recurrence. The actual adjoint
operator difference costs at most twice either fundamental
chord: for SU(2), in the required adjoint isometric
subrepresentation, ||1-Ad(U)|| <= 2||1-U||_op. This is the
original Paper.Index.adjoint_near factor (and the finite
matrix derivation in NATIVE-LOCAL-KINETIC), not a change of
norm. The actual spin sign is a unit scalar.

Now replace coarse path links successively, starting with
the first/coarsest segment and retaining the physical order
of the whole composite path. At stage s, prior segments
u<=s-1, when written as edges of level s-1, have total length

```
n_s = sum_(u=t+1)^(s-1) d_u L^(s-1-u)
    <= 2m (L^(s-t-1)-1),       t+1 <= s <= N.
```

At the first stage n_(t+1)=0. Replace each of these actual
level-(s-1) edges by its corresponding straight length-L
level-s edge list at its very same endpoints; append the
actual level-s ordered segment. Inverse edges are replaced
by the reverse order of inverse fine edges. This is a
comparison of unitary ordered products, so previously
accumulated errors are not multiplied by a later norm.
Both the original product and every intermediate comparison
product are unitary at the same physical endpoint frames.
By the finite telescoping identity the total operator norm
error at each step is <= 2 Delta n_s.

For the antiperiodic phase, a signed unit lift step on a
lattice of side n contributes (-1)^(q(k')-q(k)),
q(k)=floor(k/n), on its changing axis; this is exactly the
native spinSeam, including the negative step at its positive
predecessor. Under the original coarse physical embedding
k -> L k into side L n, q(L k)=q(k). Thus the selected
coarse sign equals the product of the L straight fine seam
signs, for either edge orientation. Multiply this on all four
axes and telescope across every original stage endpoint.
No phase difference arises from replacement; it changes
only the actual adjoint matrices. This uses the zero-center
original periodic link/all-AP spin bundle, with roots at
multiples of L as specified in §7.1. It does not identify
different winding lifts. The previous actual native
NativeBinding shift and inverse entries implement precisely
these spin signs.

Summing the replacement counts gives

```
sum_(s=t+1)^N n_s
 <= 2m ((R-1)/(L-1)-D) <= 2m(R-1)/(L-1).
```

Consequently the whole raw transport differs from the
resulting fine transport by at most

```
E_coarse = 4m (R-1) Delta/(L-1).                           (1)
```

The fine path has the exact deterministic length bound

```
sum_(s=t+1)^N d_s L^(N-s) <= 2m (R-1).                   (2)
```

The straight connector replacement does not erase an
original path probability, wave parameter or endpoint.
It is a pointwise comparison on one path occurrence.

## 2. The separate microscopic elementary-face price

For each x in the actual root i's R^4 disjoint centered fine
children, its direct fixed coordinate-order fine connector
from the embedded root has length <= 2(R-1): the centered
integral digits range from -(R-1)/2 to +(R-1)/2 in each
coordinate. This is the actual Cartesian child decomposition,
independent of the smoothing-tail endpoint distribution.

In the variance argument of Angle §2 compare the original
transport U_pi from fine z into the root frame with that
direct child connector. Left multiply by the inverse of the
child connector to read in the x frame. After the replacement
(1) the resulting ordered fine route from x to z has length

```
d <= 2(m+1)(R-1).
```

It lies in the complete regular raw query hull. Sort the
signed steps into the prescribed coordinate order by
adjacent exchanges across distinct axes, then cancel
opposite adjacent steps within each axis. At most d(d-1)/2
adjacent exchanges are needed by the elementary inversion
count. All intermediate routes have length <= d, so their
vertices and exchanged elementary plaquettes lie in the
actual enlarged lifted hull established earlier. The x,z
endpoint lifts are unchanged. Therefore every exchange costs
the adjoint norm <= 2 delta0 of the **actual finest face**,
not the coarser Delta bound. Opposite adjacent steps cancel
exactly, including the physical seam sign. The final path
is the prescribed direct coordinate path between the same
lifted x and z. Its all-AP sign is equal to the initial
phase by the same floor telescoping (fixed lift).

The actual comparison to direct transport in the x frame
thus has operator norm error at most

```
E = 4m (R-1) Delta/(L-1) + 4(m+1)^2(R-1)^2 delta0.        (3)
```

This retains both genuinely different physical smallness
parameters. In particular E^2 <= C_(J,L)
(R^2 y^(-3chi/2) + R^4 y^(-2chi)). The estimate is uniform
over the entire original path roster; it introduces no
pointwise restriction on v or the selected endpoint.

## 3. The complete actual weighted variance and improved power

Use the actual original weights w_(i,z,pi), including
all path occurrences even with the same endpoints. The
strict finite NativeBinding row/column results and actual
original composition give row mass 1 and column mass R^-4
for the whole normalized raw column bar B. The physical wave
and field normalization of the actual B remain separate:
B=R^(3/2) exp(W/2) bar B with the original deterministic
sum W of wave parameters. No wave is removed from its
physical reading; bar B is precisely the scalar-normalized
matrix in Angle §1.

For each actual root i, let V_i be the variance in its root
frame for these original weights. Then the exact deficit is

```
||v||^2 - ||R^2 barB v||^2 = R^4 sum_i V_i.
```

Irregular roots use only their variance upper bound by the
weighted second moment; by the actual column mass, their
total contribution is at most ||1_A v||^2, where A
contains every possible original input and child of each
irregular root. Their contribution is not restricted to a
fixed set of eigenvectors.

For a regular root, V_i is no larger than the squared
distance to any prescribed root-frame vector. Use the
direct child transport of v(x), then average over its
R^4 disjoint children. Multiplying by R^4 cancels this
child normalization exactly. Using (3), for the regular
part we keep all the original terms and use

```
||v(x)-W_(x,z,pi) v(z)||^2
 <= 2 ||v(x)-U_(x,z) v(z)||^2 + 2 E^2 ||v(z)||^2,
```

where W is the original transport read in the x frame,
U_(x,z) the direct fine path at the same endpoints. The
second term summed over children and the true original
weights is bounded by 2E^2 ||v||^2: the number R^4 of
children cancels the **actual full column mass** R^-4.
It is not a uniform distribution assumption on z in each
row; it uses the full column sum and original labels.

For the first term use the existing exact direct path
geometry: a fixed positive edge (either traversal sign)
belongs to at most C_(J,L) R^5 endpoint pairs in the
common no-alias lift. The child x uniquely identifies its
actual root; sum the original weights over paths at fixed
i,z, bounded by R^-4 via the full column mass. Each direct
path length is <= C_(J,L) R. Cauchy and telescope along
its unitary signed links give the original regular part
bound C_(J,L) R^2 G(v)^2, where G is the true original
microscopic positive-edge covariant energy. This is the
actual R^5 x R^-4 x R load, not a replacement by a single
axial sample or a restriction of v to regular roots.
It follows with no physical mass gap that

```
||v||^2 - ||R^2 barB v||^2
 <= ||1_A v||^2 + C_(J,L)
          [R^2 G(v)^2 + (R^2 y^(-3chi/2)+R^4 y^(-2chi))||v||^2].
                                                               (4)
```

Use the genuine original hot-trace good event and the
per-box irregular site budget of
ACTUAL-IRREGULAR-HISTORY-INCIDENCE, as in Concentration(5).
Then for every v=E_h v, including the zero-height eigenspace,

```
||1_A v||^2 <= (a^(1/256) + C y^(-6chi+4gamma))||v||^2.
G(v)^2 <= [28 h^2 + 120 delta0 + a^(1/256)
                    + C y^(-6chi+4gamma)]||v||^2.
```

Here h=a^(511/512), gamma=chi/32, and R<=y^gamma.
The dominant homogeneous power in (4) is
R^2 delta0 <= y^(-15chi/16), whereas the two transport errors
are bounded by

```
R^2 y^(-3chi/2) <= y^(-23chi/16)
R^4 y^(-2chi) <= y^(-15chi/8).
```

All other displayed terms are smaller at fixed selected
period on the actual original schedule. Thus we obtain the
sharpened whole-low-space deficit

```
||v||^2-||R^2 barB v||^2 <= C_(J,L,d) y^(-15chi/16)||v||^2.
                                                               (5)
```

This improves the old displayed y^(-7chi/8) power: it
separates the physical coarse-connector error and the exact
finest-face exchange error rather than paying the larger
delta=y^(-chi/2) on every swap. The original epsilon=y^(-chi/2)
still suffices; the stronger y^(-7chi/8) would also suffice
at a later onset in this analytical comparison. The original
uncut Gram polar identity and increasing high kinetic
complement use (5) precisely as before, with all physical
wave factors retained. We do not claim that the existing
native Data object has been changed or recompiled with the
improved epsilon.

## 4. Scope

All inputs belong to the same original regular moving
history and same original one-sea hot trace. No fit
trajectory, physical probability bound or native gate is
introduced by this transport proof. The physical sea and
complete all-depth marked source, common fitted history and
low-current/operator limits remain separate premises. The
comparison does not prove a fixed physical spectral gap.
No U07/U1 score transition is claimed.

Original source: MovingObserver/history.md
c26dbc421d62d55680b444919292767dfb3888b2 §1 and
MovingObserver/angle.md blob 3a56b9356cd11e1d5cac94a2577b4ffa50fd912a; exact actual Bands
74bd292239c35addb62e0774ca61a0914f78a452. Native finite
shift/phase and row/column statements are in the strict
NativeBinding and DirectPathGeometry replay receipts.

Independent exact diagnostic: run
`python check_two_error_transport.py`. It tests 200 two-stage
ordered lifted coordinate substitutions on a synthetic
noncommuting rational SU(2) field with separate prescribed
coarse connector and fine plaquette error bounds, including
101 nontrivial composite AP phases. It preserves actual
signed links and original centered child geometry, checks
the exact SU(2)-adjoint operator norm squared via the
relative unit quaternion, and checks 64 exact schedule
exponents. The synthetic field is not a sample or
construction of the fitted physical probability; the
analytic estimate uses original source premises.
