# Literal variable-order observer path moments, in row and column laws

Li Botao, project owner; OpenAI Codex, independent U07/formal lane.
Input original source main 45ce40323324dbb3897467e97e394b13cbe824d3:
`overlap_schedule_bands_dec26.md` (Bands §1, blob
74bd292239c35addb62e0774ca61a0914f78a452),
`MovingObserver/angle.md` §1 (blob 3a56b9356cd11e1d5cac94a2577b4ffa50fd912a),
and already strict native `NativeBinding.lean` (473bd7c2a7a8415b1bad7a37bce5b887fd55b9e7)
/ `DirectPathGeometry.lean` (481051fee86f81f51618e8875f7b4f53c9601b76) in this lane.
This is exact path geometry on the original deterministic probability
roster, at any fixed admitted history, rather than an estimate of the
probability of that history. In particular it does not identify a
predicted coarse link with the straight finer product: the actual
history must still pay that replacement. It extends the pure geometric
bounds beyond a fixed maximum smoothing order. No U07 score is sought.

## 1. Actual digits, paths and the two different normalized rosters

At an actual step s to s−1, L_s is an odd power of three,
m_s=J_s−1 centered independent boxes occur in the original normalized
probability column, J_s≥6, and 0≤J_{s+1}−J_s≤1.
Each coordinate digit of each of the m_s boxes is
uniform on 0,...,L_s−1, with offset
−(L_s−1)/2. All four axes are separate. The first four-axis box is
kept as the designated digit d_s, the other m_s−1=J_s−2 four-axis
digits together with the 24 coordinate orders form the full tail q_s.
Every order is counted once, even when some displacements are zero
or different labelled paths produce the same transport. This is the
actual scalar coefficient and ordered path convention of Bands §1, not
an extra optimization of the paths. The actual path transport from
the coarse root to the final site is computed in the indicated
coordinate order along the total displacement, with each negative step
using the predecessor positive-link base and its inverse transport.
Integer lifts are retained for forming the list; at each edge only
the base is reduced to the physical torus. The actual AP sign belongs
to that positive link and is inverted with it.

Given one root and all d_s,q_s, the unique successive endpoints
come from the already strict `actualChild` equivalence. Thus the
row law of the full roster is the product of the uniform box and
order labels, with probability

  product_s [ L_s^(-4) / #Q_s ].

Fix instead the *final* fine endpoint z. For every tuple of tails
(q_s) at all levels, recurse backward using the exact inverse of
`actualChild` at that level. It determines the intervening endpoint,
the first digit d_s, and finally the initial root, uniquely. Every
tuple contributes exactly the same displayed probability to the
column. Therefore the rescaled column law (multiply the total column
mass by R^4, with R=product_s L_s) is the product of the uniform
TAILS q_s only. The first digits in this column law are generally
dependent on the fixed endpoint and the tails; they are NOT
independent uniform digits. This distinction prevents importing the
row variance into the column by an unwarranted independence argument.

Both conclusions hold for the original ordered finite roster with
the actual gauge fields held fixed, without gauge probability
independence or a second selected trajectory. They remain true on a
forced root: no label is dropped by replacing the gauge transport.

## 2. Exact variable-order support, including all edge occurrences

Use R_s=product_{u=s+1}^N L_u, R_t=R, R_N=1 and
R_{s−1}=L_s R_s. In fine units the total length of the ordered list
of geometrically lifted coarse-edge occurrences is at most

  ell ≤ 2 sum_{s=t+1}^N m_s (L_s−1) R_s.

Indeed the magnitude of each coordinate displacement at stage s
is at most m_s(L_s−1)/2 and there are four axes. Each coarse edge
has geometric fine length R_s. The count includes every winding
rather than substituting a shortest cyclic path. The exact Abel sum is

  sum m_s (R_{s−1}−R_s)
     = m_{t+1}R + sum_{s=t+1}^{N−1}(m_{s+1}−m_s)R_s − m_N.

Because R_{t+j}≤R/3^j and 0≤Delta m_s≤1, this yields

  ell ≤ (2 m_{t+1}+1) R.                                    (1)

In particular the literal geometric endpoint/edge hull at initial
root t has radius at most this expression, with no maximum fine
J_N in the constant. The same bound holds for any suffix starting
at a later root. The usual direct path R^5 endpoint-pair count can use
this actual starting-order hull if its translated common box injects
into the fine torus, as required in DirectPathGeometry. No claim is
made when that original no-alias condition fails.

## 3. Second moments with exact constants and the column dependence

For a single centered integer digit, elementary finite sums give mean
zero and variance (L_s^2−1)/12. Let delta_{s,a} be the signed total
stage displacement on axis a. Under the row law of §1,

  E_row |delta_{s,a}|^2 = m_s (L_s^2−1)/12.

The total signed lift displacement on axis a is
D_a=sum_s R_s delta_{s,a}. Because the ROW digits are independent,
the exact variance is

  E_row D_a^2 = (1/12) sum_s m_s (R_{s−1}^2−R_s^2)
      ≤ R^2(m_{t+1}+1/8)/12.                                (2)

Here the exact squared-scale Abel sum has the same form as §2,
and sum_{j≥1} 9^(−j)=1/8. All four coordinates together cost four
times (2). This is a lift moment, which also bounds the minimal
periodic displacement moment.

For the COLUMN law of §1, split delta_{s,a}=d^c_{s,a}+T_{s,a}
where d^c is the designated first centered digit and T is the
sum of the m_s−1 remaining centered digits. The whole tuple of tail
labels is exactly uniform even when the endpoint is fixed. Thus
the tail sum T_a=sum_s R_s T_{s,a} is still centered with

  E_col T_a^2 ≤ R^2(m_{t+1}−1+1/8)/12.

The other summand P_a=sum_s R_s d^c_{s,a} is bounded POINTWISE by
(R−1)/2, since the telescoping sum of (L_s−1) R_s is R−1.
Minkowski on this one finite column law, without asserting that P
is independent of T, gives

  ( E_col D_a^2 )^(1/2)
     ≤ (R−1)/2 + R sqrt((m_{t+1}−1+1/8)/12).               (3)

The complete path length is more demanding than endpoint
displacement. Let L_path=sum_s R_s sum_a |delta_{s,a}| denote the
actual lifted ordered-list length (not including later fine gauge
replacement detours). By the four-coordinate L² triangle and Minkowski,
its row L² norm is at most

  (4/sqrt(12)) sum_s sqrt(m_s) R_s sqrt(L_s^2−1).

Since L_s≥3,
R_s sqrt(L_s²−1)≤sqrt(2)(R_{s−1}−R_s). Cauchy over the
nonnegative telescoping increments and §2 give

  E_row L_path^2 ≤ (8/3)(m_{t+1}+1/2) R^2.                (4)

On the column law first bound the entire primary-digit length
pointwise by 2(R−1). Its other m_s−1 digits admit the exact tail
L² triangle and the same telescope. Thus

  (E_col L_path²)^(1/2)
    ≤ 2(R−1) + R sqrt((8/3)(m_{t+1}−1+1/2)).             (5)

These bounds need no statistical statement about the physical
gauge or auxiliary RG histories. They apply to the scalar roster of
the actual ordered transport product on each fixed history.
No inverse Gram eigenvalue or kinetic lower bound is involved.

## 4. Source receiver and scope

In the counting norm the scalar-normalized step has row mass
1 and column mass L_s^-4. Conditional on the same history, Jensen
with its actual unitary ordered transports gives norm ≤1 after the
multiplicative L_s² normalization. Exact finite expansion of the
two-step source, preserving the intermediate endpoint and every
tail/coordinate-order label, gives the composition of these
probabilities, and the ordered product of actual transports.
The wave factors multiply exactly: relative to L_s², the original
physical factor L_s^(3/2) exp(z_s/2) has scalar exp(z_s/2)/sqrt(L_s).
All physical wave coefficients therefore remain in the common
actual source. These statements identify the use of the
path moments in the original MovingObserver construction; they
do not manufacture a selected history or a physical probability.

A native `ActualObserverCompose.lean` proof of the concrete original
path label/endpoint, ordered transport, consecutive row/column mass
and block composition is queued after the existing native tilt
sequence. This note is a separate exact mathematical derivation;
it does not claim that proof has passed Lean. It also does not
resolve the original history-dependent chart comparison, tilted
physical source moments, generated fitted histories, native
all-depth U04/U05 supplier, or an observer kinetic lower bound at
every intermediate physical stage. Full U07 remains gated by those
requirements and independent review.

Replay: `python check_variable_order_moments.py` gives the committed
`CHECK-VARIABLE-ORDER-MOMENTS.log`: 350 exact variable-schedule Abel
checks up to depth 39 and 99 fixed-endpoint reverse-tail column
checks with exact rational arithmetic. The diagnostic is not a proof
of the universal statements or a sample of the physical gauge law.
