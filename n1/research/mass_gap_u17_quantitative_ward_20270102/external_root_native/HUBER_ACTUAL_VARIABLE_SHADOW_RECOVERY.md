# Actual variable stationary shadow recovery: finite crossing with triangular rate loss

This is a precise scheduling correction to using an inverse-polynomial
post-block stationary width as if it were a before-L width. The actual
free occupied strip narrows after selecting L, and a neighboring
smoothing-index transition can violate the one-step rate recovery
condition at the *stable* output width. The following construction
uses the original finite plateau mechanism. It applies to the
original measured deterministic leading G1/G2 and scalar R/I shadow,
provided their actual forced-source and homogeneous receipts proved
in the previous packets are installed on each original same row.

Fix all block ratios L(j), j>=j0, from the before-L thresholds first.
For a same-index stage j, let the three actual shadow stable radii be
M1(j), M2(j), MI(j), positive and finite, at three strictly positive
widths w1(j), w2(j), wI(j). For k=1,2 choose the admissible original
homogeneous factor q_k(j)<1/4 (the before-L bound C_j L^{1-2k}
plus true winding tail). For the compensated scalar shadow choose
q_I(j)<1/4 (C0 C_j L^{-1/2} plus actual canonical-vs-shadow long
moment tail). Choose all ratios large enough for the strict
rate conversion gain g_j=L(j)/Cgeom>1, where Cgeom is the
maximum of the genuine endpoint/curvature fixed connection cost
and original sixfold conversion. For any step with input width
w>0, using an output width <=g_j w and below the corresponding
actual forced-output width ensures the genuine inherited price
provided the actual side reserves are satisfied. The proof of the
positive shadow estimate uses the actual previous width, not the
stable index j width by name.

## 1. No direct stable-width assertion at a transition

For the genuine transition from incoming smoothing j+1 to outgoing
j, original homogeneous input rho from j+1 may be much smaller
than the stable output width w_k(j), since the generated occupied
strip is inverse-polynomial in L(j+1). Instead use a positive
crossing width less than or equal to the minimum of the genuine
transition generated width, its rate conversion gain times the
incoming stable width, and the target stable j width. This is
finite because both adjacent ratios and all lower-degree actual
radii at the transition are fixed. The actual degree1 forced
source is independent of incoming degree1 and degree2. Its
crossing bound plus q_1 times M1(j+1) gives a finite actual
post-crossing degree1 radius. The degree2 forced coefficient
also uses the actual incoming and newly subtracted degree1;
using their finite crossing radii gives its finite crossing
radius and width. The actual scalar traced forced coefficient
then uses both graph radii, giving its finite crossing radius and
width. Preserve actual measured source and compensator at every
step; these are prices only, not a replacement physical bank.

No assumption that a uniform C_j bounds all possible j+1 ghosts,
or that rate recovery is automatic. The transition constants are
computed from the actual admitted neighboring pair, not an
arbitrary independent previous cap.

## 2. A finite actual plateau restores bounds in triangular order

At each fixed index j the degree1 forced coefficient admits its
same-index bound B1(j) at width w1(j), independent of old graph.
Take M1(j)>B1(j)/(1-q_1(j)) (strict margin).
While holding at index j in reverse direction, recover the actual
width by w_new=min(w1(j),g_j w_old). This reaches w1 in at most
ceil(log(w1/w_old)/log(g_j)) positive steps when w_old<w1.
At each such step the exact receiving shadow recurrence is
A_new<= B1(j)+q_1(j) A_old, even when pricing at a smaller width,
because decreasing output width decreases the positive forced
norm. At the end of width recovery the radius remains finite.
Another finite number of steps makes the radius <=M1(j), using
A_m <= q_1^m A_0+B1/(1-q_1). Then the degree1 stable bound
and width remain invariant for all subsequent same-index steps.

During this phase keep degree2 and scalar at smaller actual
positive widths and their actual finite propagated radii. At
each finite step choose their output width below the genuine
forced width supplied by the current lower-degree actual
source and below g_j times their own input width. There is no
claim of a uniform cap during these finitely many recovery
steps. Once degree1 has recovered, the actual degree2 forced
radius B2(j) and positive width w2(j) are fixed by that stable
degree1 source (including complete lower-degree subtraction).
Repeat the same width and strict-margin radius recovery for
degree2 with M2>B2/(1-q_2). Finally both graph degrees remain
stable; the actual scalar forced bound BI(j) and width wI(j)
are now fixed, and apply the same recovery to the literal
compensated scalar shadow with MI>BI/(1-q_I). The degree1 and
degree2 canonical runtime arrays are priced by one fold each
at each step, as in the previous shadow proof. Only their
unfolded proof shadows enter their own homogeneous recurrences,
so there is no repeated loss of a width/folding constant.

The sum of the three required phase lengths is finite. All
intermediate finite constants and widths are determined from
the actual neighboring transition and actual fixed-stage primitive
bounds, before compiling the physical selected fit. Choose
the established original delay/side lower thresholds on that
finite list. A shrinking-width intermediate stage cannot use
a winding tail bound at the larger stable width.

The purely gauge C3/C4 and C2 recurrences use their genuine
before-L classical/loop bounds and own prescribed rates. They
are separate prerequisites on the same row, not extra matter
shadow recovery factors. If their original transition receipt
also needs finite recovery, include the corresponding finite
number of steps before the matter phases rather than assume
a stable classical input.

## 3. One preselection works for every cutoff

All stable same-index data and all genuine neighboring transition
data can be chosen from the original deterministic coefficient
sources before the final coupling schedule. Calculate the
finite required recovery length N_j for transition j+1 to j,
and a finite delay threshold X_j paying every intermediate
true width, side margin, owner radius, and polynomial constant
that has actually been proved finite. There is at most one
neighbor pair per j. In forward finer-depth order choose
the length of plateau j at least N_j and sufficiently long
to reach the next transition threshold, preserving the original
adjacent coupling x+=a log L and true original side bounds.
When initial x at the start of plateau j must already exceed X_j,
compute the full sequence of fixed block ratios, stable radii,
and finite transition data first, then choose the preceding
plateau j-1 long enough also to attain X_j. There is no cyclic
dependence on unknown future fitted wave/gauge values in this
deterministic scheduling step; any such input must instead be
provided by the actual deterministic row receipt.

For any later finite UV cutoff begin with its actual bare zero
matter graph/scalar source at the current selected index. It is
inside the stable radii. Reverse traversal remains stable within
that plateau until its outgoing transition, then encounters a
full coarser recovery plateau of the predetermined length N_j.
Induction down the finitely many visited plateaux gives the
same fixed-price envelopes at each physical index, independent of
how far the bare cutoff is extended. For levels within a recovery
plateau use the larger explicitly computed envelope at that exact
position (or the maximum of the stable and all recovery radii,
minimum of widths), not falsely the stable bound there. These
finite local envelopes are precomputed from the single next finer
stable input. This proves no infinite product of large post-block
constants and avoids assuming a neighboring stable-width
contraction C_j L_j a_j >= a_{j-1} that can fail for inverse-power
widths.

Scope: deterministic shadow schedule construction. The actual
same-row forced coefficient bounds, complete signed generated label
prices, exact canonical fold/old unit radius, and true side
inequalities remain the concrete source receipts. In particular
this does not create the actual integrated selected RG fit, whose
real lower scalar normalization and all-role source must still
be supplied. No score.
