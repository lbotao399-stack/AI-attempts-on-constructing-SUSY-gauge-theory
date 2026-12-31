# A fixed reference for the two currents

[Current space](CURRENTS.md) · [Signed breaking](BREAKING.md) · [Normalization](NORMALIZATION.md) · [Reflected pair](REFLECTED.md) · [Verification](VERIFY.md)

A test for the second divergence has two uses. It determines the
only candidate for the current ratio, and it can be used at the
cutoff before the other correlations are examined. Here is a
separated, position-space calculation for Step 25. The free
calculation has no short-distance hypothesis. Its application to
the interacting measure requires a comparison, stated below at two
different strengths. The Lean namespace is `ChargeLimit.Born`.

The [nonconservation theorem](ANOMALY.md) and the [countable library](CALIBRATION.md)
give an alternative for identifying the coefficients of interacting charged
laws. That argument guarantees a successful slot somewhere in a fixed list.
The comparison below concerns one prescribed profile and spectator.

## The explicit free test

Use the article's hermitian Euclidean matrices and indices $0,1,2,3$
with time last. Write $x=y-p$ for the second point minus the first,
$R=|x|^2$, $V=\sum_i x_i\gamma_i$, and $M=\gamma_k\gamma_l$ for
$k\ne l$. Work off $x=0$. Choose the scalar line $1/R$ and define

\[
 D=-\tfrac12\gamma\cdot\partial(1/R)=V/R^2,\qquad
 H_{ik}=-\tfrac12\partial_i\partial_k(1/R)
       =(\delta_{ik}-4x_ix_k/R)/R^2 ,
\]

\[
 B_{ij;kl}=H_{ik}\delta_{jl}-H_{il}\delta_{jk}
             -H_{jk}\delta_{il}+H_{jl}\delta_{ik}.
\]

These formulas fix a convention for the free Dirac and
curvature pair. The comparison factor may absorb an overall
nonzero constant including the common color multiplicity,
propagator constants and an ordering sign. The file
[on the scalar potential](ChargeLimit/BornPotential.lean) proves
the Hessian formula. [Harmonicity and the spin gradient](ChargeLimit/BornMassless.lean)
and [both Dirac equations](ChargeLimit/BornDirac.lean) use
real Fréchet derivatives. No value of a contact distribution at zero
is used.

Choose the spectator $(k,l,1)$ at $p$. The entry at $(i,j,b)$ at $y$
is $B_{ij;kl}(D C)_{b1}$ in this convention, where $C$ is
`Paper.chargeConj`. Column 1 of $DC$ is column 0 of $D$.
The [sum over the article's labels](ChargeLimit/BornKernel.lean) with the
actual `euclideanRows` gives column 0 of the matrices

\[
 S_\mu=Q\gamma_\mu D,\qquad T_\mu=\gamma_\mu QD,\qquad
 Q=\sum_{i,j}B_{ij;kl}\gamma_i\gamma_j.
\]

Bilinear labels have coefficient zero. Both orientations are present.
The [reflection identity](ChargeLimit/BornReflect.lean) writes $B$ as
$2/R^2$ times the two-row minor of $I-2xx^\top/R$.
Using [$V^2=R I$](ChargeLimit/BornSlash.lean) gives
[$Q=4VMV/R^3$](ChargeLimit/BornBlade.lean), hence

\[
 \frac{S_\mu}{4}
    =\frac{2x_\mu VMV}{R^5}-\frac{VM\gamma_\mu}{R^4},\qquad
 \frac{T_\mu}{4}=\frac{\gamma_\mu VM}{R^4}.
\]

Differentiate in the second slot. In $S/4$ the radial derivative
contributes $-8VMV/R^5$ and the second term contributes its
opposite, using $\sum_\mu\gamma_\mu M\gamma_\mu=0$. In $T/4$ the
two terms are $4M/R^4$ and $-8M/R^4$. Thus

\[
 \partial\cdot S=0,\qquad
 \partial\cdot T=-16M/R^4 .
\]

See the [expansion](ChargeLimit/BornColumns.lean),
[trace](ChargeLimit/BornTrace.lean), [derivative sums](ChargeLimit/BornDivergence.lean)
and [pointwise identities](ChargeLimit/BornIdentity.lean).

Take any nonzero, real, nonnegative compact smooth $g$ supported
in strictly negative time and put $g^\theta(p)=g(\theta p)$.
The two compact supports have a gap. In particular

\[
 I_g=\int g^\theta(p)g(y)|y-p|^{-8}\,dp\,dy
\]

is [finite and strictly positive](ChargeLimit/BornPositive.lean).
Place the derivative on $g$ in the second slot, as in the lattice
difference test. [Integration by parts](ChargeLimit/BornParts.lean)
gives the opposite sign. For $(k,l)=(0,1)$, row $0$,
$(\gamma_0\gamma_1)_{00}=i$. The two resulting numbers are

\[
 \boxed{\mathcal S_g=0,\qquad \mathcal T_g=16iI_g.}
\]

[`reference`](ChargeLimit/BornResult.lean) gives both values.
[`column_second`](ChargeLimit/BornTable.lean) identifies the
answer with the sum of separately [absolutely integrable terms](ChargeLimit/BornIntegral.lean).
An [explicit unit-integral bump](ChargeLimit/FreeBump.lean) is
supported within radius $1/16$ of $-e_3/4$.

## Comparison on the signed ordered table

Let $D_0$ be the limiting table. Fix one spectator
`Paper.Field.strength 0 1 1`, spin row zero, and write $m(z,y;q)$
for the [ordered divergence test](ChargeLimit/BornTrial.lean)
with current $zS+yT$. Set $m_S=m(1,0;q)$ and $m_T=m(0,1;q)$.
A `Witness` means that $q$ has compact ordered support and $m_T\ne0$.
The profile $q_s$ is the product of $g^\theta(\cdot/s)$ and
$g(\cdot/s)$, with $s>0$. The second derivative test uses
$\partial_\mu[g(\cdot/s)]$, including the chain factor $1/s$.

* **One comparison suffices.** At one scale and for one complex $a$,
  [`Within`](ChargeLimit/BornWindow.lean) asks for
  $|a m_T-16iI_g|\le 8I_g$. Then $|a||m_T|\ge 8I_g$.
  There is no assumption on the first column. Convergence of the
  normalized sum to the displayed free value implies this error
  bound eventually.
* **A stronger entrywise hypothesis has an additional consequence.**
  [`UV`](ChargeLimit/BornUV.lean) asks for one sequence $s_n\to0^+$
  and common complex factors $a_n$ such that each differentiated
  two-point reading with nonzero coefficient in the second row
  combination, multiplied by $a_n$, tends to the corresponding
  free integral at unit scale. This is a finite list at each $n$.
  For every $\epsilon>0$ one obtains a fixed $s\in(0,\epsilon)$
  giving a witness. Moreover the support of the first coefficient
  array is [contained in that of the second](ChargeLimit/BornSupportRows.lean).
  Thus the same hypothesis gives $a_nm_S\to0$ and
  $a_nm_T\to16iI_g$. Any fixed conserved combination must have
  $y=0$. In using a running or mixed normalization one must
  check whether this stronger common-factor hypothesis holds.
  A comparison of the second sum alone has no such implication.

Here the continuum table is given first. The selected $s$ is then
held fixed throughout the cutoff limit. There is no uniform
short-distance estimate on the microscopic sequence in this argument.

## Reading one ratio at the cutoff

Linearity implies $m(z,y;q)=zm_S+ym_T$. Put $d=-m_S/m_T$.
[`Witness.forced`](ChargeLimit/BornRatio.lean) gives $y=zd$ for
every solution of the two-point Ward equations. When $z\ne0$ the
result is independent of the reference. The determinant of two
candidate coefficient vectors vanishes even without dividing by $z$.

For one fixed witness take $a_N,b_N$ to be the signed lattice
breakings of the two columns at that profile. [`signed_columns`](ChargeLimit/BornSigned.lean)
uses scaling and ordinary ordered two-point convergence.
[`clover_columns`](ChargeLimit/BornSigned.lean) does the same for
the four-plaquette current, under the [two column comparisons](CURRENTS.md)
of `Cube.Calibration`. In either case $a_N\to m_S$ and $b_N\to m_T$,
so $|b_N|$ is eventually bounded below by a positive number.
For any fixed $z$ use one sequence

\[
 d_N=-a_N/b_N,\qquad y_N=z d_N .
\]

It converges to the forced choice. The [exact finite linearity](ChargeLimit/BornLinear.lean)
uses separation of the test to remove the contacts. Consequently the
breakings with this choice cancel at the reference [exactly for all
sufficiently fine cutoffs](ChargeLimit/BornExact.lean). The two
versions of $d_N$ have difference tending to zero.

Under `BoundedLimit`, [`Columns.selection`](ChargeLimit/BornFit.lean)
says that the [one-sided criterion](BREAKING.md) on the original
breaking with these fitted rows is equivalent to existence of
some $y$ satisfying `Quiet` for that $z$. [`Columns.all_orders`](ChargeLimit/BornFit.lean)
then covers all separated orders with the same limiting coefficients.
Only the coefficient choice is automatic. The other tests in the
one-sided criterion still need estimates. The [normalization result](NORMALIZATION.md)
also determines the overall scale in a charged realization.
