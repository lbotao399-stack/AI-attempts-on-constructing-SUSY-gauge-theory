# The subtraction and the zeros of the ordinary law

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · U1.U10 and U1.U18 · adjoint overlap

## Which choices matter

On a box with physical volume $V$ write $A(z)$ and $P(z)$ for the
two actual mass-zero integrals at the holomorphic bare coupling
$b(z)$. Write $F=e^{-W}A$, $F_P=e^{-W}P$. All estimates use
the same $W$ for both ensembles. The coupling interval is positive
in length and contained in $[0,R/8]$. All constants in the following
disk bounds are independent of period and cutoff.

[Ordinary](SectorGap/Ordinary.lean) requires $W,F$ holomorphic on
$|z|<R$, agreement of $W$ with the real subtraction on the interval,
$|F|\le e^{MV}$ there and throughout the disk, and one real witness
$|y|\le R/8$ with $|F(y)|\ge e^{-DV}$. The witness can move with the
box. No magnetic bound is needed to compare two such choices.

The [multiplier argument](SectorGap/DiskControl.lean) uses the disk
of radius $3R/4$ about $y$. It divides out the common finite
Blaschke product, retaining the upper bounds after peeling. Applying
the disk estimate to the remaining zero-free denominator gives
$\lvert h(z)\rvert\le e^{3(M+D)V}$ on $|z|\le R/8$ when
$G=hF$ and $G$ has the same upper bound. This also bounds $h$ at a
common zero. Equality of the two unsubtracted readings on the real
interval extends by analytic continuation. Take $h=e^{W-W'}$ and
then interchange the choices. Thus $|w-w'|\le CV$ for their real
subtractions, with $C$ depending on the two sets of constants.
The [one-sided estimate](SectorGap/Ordinary.lean) needs just one
anchor.

[Repricing](SectorGap/Reprice.lean) transfers the small-box and
twist bounds. In [ShiftLimits](SectorGap/ShiftLimits.lean) a further
subsequence makes the bounded difference divided by $V$ converge
inside the estimate. The limiting ratio and energy do not change,
and the deficit changes by at most $C$. This preserves the bounded
deficit sign and, when used, the energy growth test. The returned
period and cutoff choices are unchanged. In particular
[simultaneous](SectorGap/AllLower.lean) transfers the selected
vacuum lower bound to **every** ordinary subtraction on the disk.
Each has its own constant. `conditional_for_all` permits the
programme to choose the subtraction after selection.

## Constructing a subtraction on the actual family

[Drive](SectorGap/ZeroLattice.lean) prescribes $b$ on the doubled
disk, continuous on its closure, with the actual real values on the
family. Schwarz reflection makes $b(0)$ real. The finite ordinary
integral is positive there, so it cannot vanish identically.
Using the pinned `Recon.Moment.factorization`, `Drive.exists_list`
supplies a finite list of all roots with multiplicities inside
$|t|\le 2/3$, where $t=z/(2R)$. Write

$$
B(t)=\prod_{j=1}^q\frac{t-a_j}{1-\bar a_j t},\qquad
A(z)=B(t)H(z).
$$

The witness $H$ is holomorphic on the doubled disk and zero-free
on the stated closed subdisk. The list may be empty. [SymmetricLog](SectorGap/SymmetricLog.lean)
constructs a holomorphic subtraction $W_*$ on the working disk by
symmetrizing a logarithm of $H$. Thus

$$
e^{2\Re W_*(z)}=|H(z)|\,|H(\bar z)|,\qquad
|e^{-W_*(z)}A(z)|^2=|B(t)|\,|B(\bar t)|\le1 .
$$

No branch of the logarithm of $A$ is used. The finite measurements
in [ZeroCosts](SectorGap/ZeroCosts.lean) depend only on the roots
and the actual integrals.

* `Count` requires $q\le K V$. It is equivalent to the witness
  bound for this normalization. Each factor has modulus at most
  $4/5$ on $|t|\le1/16$. Conversely the $q$th forward difference
  of the monic numerator has magnitude $q!/(16q)^q$ on the grid
  $t=k/(16q)$ for $0\le k\le q$ and $q>0$. The [monic estimate](SectorGap/MonicGrid.lean)
  and the denominator bound give a node with
  $|B|\ge(e^{-1}/64)^q$. For $q=0$ use the origin.
* `Relative` requires
  $|B(t)||B(\bar t)||P(z)|^2\le |A(z)|^2 e^{2MV}$ on the disk.
  This is equivalent to the common partition bound. At a zero
  one first proves the compensated bound off the zero set and
  uses continuity. Cancellation at the zero itself would be invalid.

On the real interval the [readings](SectorGap/ZeroRead.lean) are
$Y=|B|$, $Y r$ with $r=P/A$. In the mesh version the signed cross
reading at $x<y$ is
$-3Y(x)Y(y)(r(y)-r(x))/(4\pi^2 V(b(y)-b(x)))$.
[ZeroFamily](SectorGap/ZeroFamily.lean) proves the transfer to the
family tests. The [rational-window application](ratio-windows.md)
uses a different sign criterion and needs no growth test.

## Recovering the tests from a larger disk

Assume the common compensated bound on radius $2R$ and an ordinary
witness in $|y|\le R/4$. [ScalarCost](SectorGap/ScalarCost.lean)
bounds $q$ by $(M+D)V/\log(22/19)$ since each factor at the witness
has modulus at most $19/22$. Removing the product gives the Schur
function $e^{-MV-W}H$. Two Harnack comparisons with factors $19/13$
and $7$ give on the working disk

$$
-MV\le\Re(W-W_*)\le\bigl((133/13)(M+D)-M\bigr)V .
$$

[Outside.inherit_tests](SectorGap/ZeroBuffer.lean) transfers the
original local tests to any complete listing for this same drive.
This direction uses the larger disk. Having a listing alone gives
neither a uniform count nor a magnetic estimate. [check_zeros.py](check_zeros.py)
checks finite instances and constants. It provides no thermodynamic
or continuum bound.
