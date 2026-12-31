# Two-point tests before choosing a sector

The sharp expansion already needed for the ring gives a way to
transfer logarithmic running to the sectors. This removes the
reflected four-insertion estimate from this step. A time-axis
version supplies the [anomaly probe](one-pair.md) as well.

These are conditional implications. The mixed estimates below, the
expansion bound and the [other inputs](closure.md) are open for the
interacting overlap law. In particular reflection positivity for
the reconstruction is still required.

## 1. Which finite observations are needed

Use the exact mass-zero prescription $R=\mathrm{zeroRen}(X)$.
Keep the normalization, order, signs and centering of `R.corr`.
The mixed readings below have no additional subtraction of sector
means. Let $P_j(x)$ be the nonnegative unit-mass
[bump](SectorGap/Bumps.lean) of radius $1/(j+1)$ about $x$, and
write $e_0$ for the Euclidean time unit vector. For labels $V_a,V_b$
set

$$
 W_{ab}(u,v;j,i,N)=R.\mathrm{corr}_{iN}
       ((V_a,V_b),(P_j(u e_0),P_j(v e_0))).
$$

Write $p_a=1$ for $a=0,1$ and $p_a=0$ for $a=2,3,4,5$. The
weight for a normalizing scale $h$ is

$$
 w_{ab}(h)=h^6\log(1/h)^{p_a+p_b}.
$$

For fixed labels and target matrix $L$ require `Point.valid`.
Each label belongs to `Label.dim 6`, the determinant of $L$ is
nonzero, and $L$ is block diagonal in the split $2+4$.
The same target and labels must work at all requested precisions
on a given subgrid. A frequent observation means

* for arbitrarily large width indices $j$,
* for arbitrarily large period indices $i$, depending on $j$,
* for arbitrarily large cutoff indices $N$, depending on $i,j$.

These quantifiers use [`layers`](SectorGap/FinitePrice.lean).
A single diagonal sequence across all three indices would not give
the conclusion. Different entries may use different sets of good
indices. The tolerances are for the modulus of a **complex**
difference.

### Three-entry option

Use the named current in the last four positions.
[Three nonzero coefficients](three-entries.md) suffice, one scalar
pair and two current diagonals. The Ward identity on the charge
defect removes a potential fourth measurement.

### General time-axis option

[`AxisTest.Ray`](SectorGap/RayWords.lean) asks on each subgrid
having a Schwinger limit for such $V,L$ with $V_0=n.\phi$,
$V_1=n.\bar\phi$ and $L_{01}\ne0$. Here $n$ is the list of names
used in the charge identities. For each entry and every $\epsilon>0$,
for all sufficiently small positive $d$ require frequently

$$
 \left|w_{ab}(d) W_{ab}(0,d;j,i,N)-L_{ab}\right|\le\epsilon .
$$

Only the *existence* of a limit enters the choice of subgrids.
The observations themselves are on finite lattices. This option
uses 36 entries at one moving distance. The same test supplies
both conclusions by §§2–5.

### Four-position option

[`Point.Two`](SectorGap/Two.lean) permits other labels. No scalar
entry needs to be specified. Use the independent qualitative
[probe](one-pair.md) for the anomaly. On each increasing subgrid
of both index maps and for each $\epsilon>0$ one needs some
$0<r,s<1$ with $r,s\le\epsilon$ and
$|\log(1/r)/\log(1/s)-1/2|\le\epsilon$. For each row of the
following table, and each $a,b$, require frequently
$|w_{ab}(h) W_{ab}(u,v;j,i,N)-M_{ab}|\le\epsilon$.

| Earlier $u$ | Later $v$ | Distance $d$ | Scale $h$ | Target $M$ |
|---|---|---|---|---|
| $0$ | $2r$ | $2r$ | $r$ | $L/64$ |
| $r$ | $2r$ | $r$ | $r$ | $L$ |
| $0$ | $r+s$ | $r+s$ | $r$ | $L$ |
| $r$ | $r+s$ | $s$ | $s$ | $L$ |

The same $r,s$ work for all 144 entries. `TwoStable.test` gives
a sufficient version with eventual observations on the full grid.
The [reflected price](finite-price.md) remains a separate sufficient
option. Its transfer argument does not use the sharp exponent below.

## 2. Taking the three lattice limits

For a selection with separated functions $G$, fix $u<v$. First
take the cutoff limit at fixed period and fixed profile, then the
period limit. For sufficiently narrow profiles the support boxes
are ordered. Continuity at the distinct centers gives the final
width limit [`Profiles.value`](SectorGap/Limits.lean). Thus a
frequently small distance from a fixed target gives a closed bound
on the corresponding value of $G$. Taking a smaller tolerance
before each limiting argument removes equality at the boundary.
No continuum estimates uniform in the box size are used in this
passage.

In the four-position option, taking tolerances $1/(q+1)$ gives
[`Steps`](SectorGap/Two.lean). In the time-axis option we first
obtain the limit along $d\downarrow0$ for $G$. Translate the
earlier point to zero. Put $r_q=\exp(-(q+1))$ and $s_q=r_q^2$.
For $d=h x$, $h\downarrow0$, $x\to k>0$, we have

$$
 \frac{w_{ab}(h)}{w_{ab}(hx)}
 =x^{-6}\left(1-\frac{\log x}{\log(1/h)}\right)^{-(p_a+p_b)}
 \ \longrightarrow\ k^{-6}.
$$

[`scale_limit`](SectorGap/RayRate.lean) proves the rescaling
for arbitrary filters. The four ratios in the table are $2,1,1+r,1$.
This gives [`Trace.steps`](SectorGap/RaySteps.lean). At this
stage all the values are still mixed.

## 3. The same scalar entry gives a fixed anomaly probe

The chiral identities give trivial rotation of both scalar labels
in the reconstructed space even if their representatives change by
a null field. Translate the first insertion to zero and use the
unit-vector rotation of [Recon](../reconstruction_leaves_20261230/Recon/Proof/TurnCut.lean).
[`radial`](SectorGap/RayRadial.lean) gives
$G_2(y_0,y_1)=Z(\|y_1-y_0\|)$ for this pair of labels at distinct
points. Write $b=L_{01}\ne0$ and $r=\exp(-m)$. The scalar estimate
and the product-filter form of §2 give

$$
 m^2 r^6 Z(r\|y_1-y_0\|)\ \longrightarrow\ b
 \quad\text{as}\quad (m,y)\longrightarrow(+\infty,(0,e_0)).
$$

Consequently there is one neighbourhood of $(0,e_0)$ on which
the error is at most $|b|/2$ for *all* sufficiently large $m$.
Choose two ordered normalized bumps $f,g$ supported in that
neighbourhood, once. In the original dilation convention
$f_r(x)=f(x/r)$. The [change of variables](SectorGap/RayVolume.lean)
in eight real dimensions gives

$$
 m^2 r^{-2} S_2((n.\phi,n.\bar\phi),(f_r,g_r))
 =\int f(y_0)g(y_1) m^2r^6 Z(r\|y_1-y_0\|)\,dy .
$$

The right side stays within $|b|/2$ of $b$. In particular the
unweighted $r^{-2} S_2$ tends to zero, with modulus at least
$|b|/(2m^2)$ on the tail. This contradicts any geometric
envelope. [`Trace.scalar`](SectorGap/RayProbe.lean) and
[`Ray.probe`](SectorGap/RayUse.lean) supply the required
`Probe.Paths`. The dependency order is important. The charge
construction has already supplied the chiral transformation law
when this probe enters [the dilation argument](SectorGap/ChargeGrid.lean).
Anomaly nonvanishing is a later consequence.

## 4. Returning to the time-zero plane

The sharp energy estimate is for spacelike pairs at equal real time.
The four rows are instead evaluated in the interior of the tube.
[`Turn.at_pair`](SectorGap/TurnLink.lean) relates these at **fixed**
$u<v$. Here are the steps.

1. Apply the strip theorem of Recon to a wedge word. Compensate the
   boost of the arguments by acting on the labels. The label orbit
   has a finite expansion with entire coefficients. On the real edge
   covariance of the fields and invariance of the vacuum give a constant.
   [Strip uniqueness](SectorGap/TurnStrip.lean) gives the same identity
   at the quarter turn $i\pi/2$.
2. This boost sends the spatial points $u e_3,v e_3$ to the imaginary
   time points used by `euclid`. The fixed tuple is in the open tube
   after rotation, so sufficiently narrow supports are admissible.
   Integrate the continued function against a product of shrinking
   bumps and use continuity in the tube. Uniqueness identifies the
   function with any prescribed continuation of the same word.
3. [Translate the real-time smears](SectorGap/TurnShift.lean) to
   centers $0,d e_3$, $d=v-u$. Their labels are rotated back by the
   inverse quarter turn. They still have weight at most six. This
   proof applies in the mixture and in each sector with operators.

The width limit in this argument is taken separately for each
strictly positive separation. There is no uniform boundary-limit
claim at coincident points.

## 5. Why the sector fluctuations disappear

Use [`ExpansionBound`](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/Expansion.lean)
on the **same selected mixture** as the ring proof. Before the
continuity and covariance regularization, apply `SharpRemainder`
with input weights $6,6$, output weight $12$, shape constant one
and filtration step $N=5$. The filtration through five is zero.
The coefficient $U(d)$ obeys, for every linear functional $\ell$,

$$
 |\ell(U(d))| \le B_\ell d^{(5-1-12)/2+\delta}
                 = B_\ell d^{-4+\delta},\qquad \delta>0 .
$$

The other relevant estimate is the energy bound on the diagonal
smooth matrix elements of the pair minus its scalar and field
terms. Its coefficient is $C d^\delta$. See
[`Micro.sharp`](SectorGap/MicroSharp.lean) and
[`Micro.pairs`](SectorGap/MicroUse.lean). A polynomial bound
with an unspecified exponent would not justify the next step.

Fix one distance. Localize that diagonal bound to every measurable
set of sectors, using the localization operator on the vacuum.
It commutes with the compact smears and the energy powers.
[`Micro.localize`](SectorGap/MicroLocal.lean) applies the
pointwise limit lemma of `LatticeDag.Sectors`. Since the vacuum is
normalized and has energy zero, the same bound holds for the
sector vacuum almost everywhere. Compare with the mixture. The
common scalar coefficient cancels. If $Y_\lambda$ and $Y$ are
the two continued readings of §4, then

$$
 |Y_\lambda-Y-(\ell_\lambda-\ell)(U(d))|
 \le 2C d^\delta .
$$

Here $\ell_\lambda$ and $\ell$ are linear vacuum means from
[`MicroMean`](SectorGap/MicroMean.lean). Intersect the conull sets
over the countably many distances in §2. Now fix the sector
$\lambda$ and use the coefficient estimate for the single
functional $\ell_\lambda-\ell$. Its constant can depend on
$\lambda$. All rows satisfy $0<h\le d$, and $|w_{ab}(h)|\le h^4$
for $0<h<1$. For $d\le1$ this gives

$$
 |w_{ab}(h)(Y_\lambda-Y)|\le(2C+B_{\ell_\lambda-\ell})d^\delta
 \longrightarrow 0 .
$$

[`Micro.compare`](SectorGap/MicroAxis.lean) and
[`Steps.row`](SectorGap/TwoRows.lean) pass the 144 limits to almost
every sector with the original scales. Finally subtract the
sector's own one-point factors. They are fixed scalars times a
weight tending to zero. This proves [`Point.extra_two`](SectorGap/TwoTransfer.lean)
for every admissible decomposition.

This argument does not claim a uniform bound over sectors or an
$L^2$ convergence rate for the mixture. It also leaves the
[Ward argument](ward-obstruction.md) for excluding `GaussFour`
and the physical reflection and rank estimates intact.

## 6. Small checks

[`check_axis.py`](check_axis.py) uses a synthetic matrix with the
spin signs of [the reference](finite-price.md) and nonzero errors
in every entry. It evaluates the logarithmic weights at 220 decimal
digits, checks the four normalizations at six pairs of scales and
tests the eight-dimensional volume factor on a discrete average.
It also checks 60 exact rational examples of the sector comparison
with a common scalar, a sector-dependent coefficient and two
remainder terms. The zero-gain example tests the use of the weaker
$d^4$ bound in §5. A separate check of the three-entry argument
uses two spin rotations, the charge of the gamma trace, four mirror
phases and a control violating the charge-defect identity. These
calculations have no interacting data.
