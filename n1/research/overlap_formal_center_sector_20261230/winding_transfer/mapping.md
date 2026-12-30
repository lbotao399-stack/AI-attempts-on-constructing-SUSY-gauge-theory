# Finite comparison at one anchor

This is a conditional H1 estimate. It starts after the expansion has
assigned the records and proved the spare exponential and principal
bounds on their original support data. It does not prove those analytic
inputs or change any field, transport, scalar compensation, or sector.

## Projected cover

Work in one coordinate with period $n$, and take an integer box radius
$b\ge1$. Represent each projected box as a list of at most $2b+1$ residues,
including any repeats. The number of boxes is $M$. The two witnesses in
`WindingRoot.Valid` are alternatives.

* For a lifted nearest-neighbor walk choose its orientation to have positive
  rise and translate its lift by a multiple of $n$ into nonnegative
  coordinates. If its rise plus one is at least $n/D$, the walk visits at
  least $\min(n,1+\mathrm{rise})$ different residues. This covers winding
  even if its terminal residue equals its initial one. The required lifted
  walk must be available on the witness. Endpoint equality alone would
  not suffice.
* For separated residues on the cycle let the support be any subset of
  a connected cover. Projecting paths from the cover gives a walk in the
  projected union, allowing holds and seam edges. Cyclic distance from the
  first endpoint changes by at most one. Hence distance $d$ requires
  $d+1$ distinct residues in the union. The support itself can consist of
  just the two endpoints. If boxes only meet through enlarged or bridging
  regions, count those regions too or use an independently justified
  larger radius. For an ambient diameter choose a coordinate witnessing
  the required separation, adjusting the fixed integer $D$ for the norm.

Either witness gives $n\le D(2b+1)M\le3DbM$ for the stated separation.
For a fixed integer $h\ge1$ this gives
$m=\lfloor n/(3Dbh)\rfloor\le\lfloor M/h\rfloor$. No disjointness is used. Theorems
`WindingCover.diameter` and `connectedDiameter` cover the two cases.
For a winding whose endpoint residues coincide, use the lifted walk or
an independently separated pair of covered residues.

## Recursion

Use steps $s,\ldots,s+d-1$ and terminal error zero at $s+d$. Write
$R_j=B^{2m_j}$ for $B\ge2$. Each retained record has a nonnegative cost
$c$ and allowance $a$ satisfying $B^{2\lfloor M/h\rfloor}c\le a$ after the cancellations.
Theorem `WindingRoot.sum_charge` gives $R_j\sum c\le\sum a$. Retain
the faster image errors with their own allowance $I_j$ after multiplying
them by $R_j$. Require $I_j+\sum a\le A$ for all steps in this window.
Theorem `WindingRoot.anchored` assumes
$$
 R_j e_j\le R_j(K e_{j+1}+\sum c)+I_j
$$
only when $R_{j+1}e_{j+1}\le2A$. Choose $g\le m_s$ with
$2K\le B^{2g}$. When $T_{j+1}\ge (L/2)T_j$ for $T_j=n_j/b_j$ and
$L\ge4$, flooring gives $m_{j+1}\ge2m_j\ge m_j+g$.
For $F_j=R_j e_j$ the resulting inequality is
$2F_j\le F_{j+1}+2A$. Downward induction gives
$$
 e_s\le 2A(1-2^{-d})B^{-2m_s}.
$$
Theorem `WindingTail.transfer` also allows a nonzero terminal load
$F_{s+d}\le2A$, adding $2^{-d}F_{s+d}$ to the load bound.

The Lean statements use natural numerators in a common cost unit $1/H$,
so exact nonnegative rational costs are covered by clearing denominators.
The same inequalities over nonnegative reals follow by the displayed
induction. This last interpretation is outside the Lean files. For any real
spare factor $e^{-\delta M}$, $\delta>0$, take $B=2$ and
choose a fixed integer $h\ge1$ with $2\log 2/h\le\delta$.
Then $B^{2\lfloor M/h\rfloor}\le e^{\delta M}$, so the grouped
payment in `anchored` holds with the same allowance, and
$$
 2^{-2m_s}\le 4\exp[-(2\log2)T_s/(3Dh)].
$$
The common envelope $A\le C w_s$ needs the actual bound at each
later scale on the same trajectory. No additional growing prefactor
is included in this estimate.
