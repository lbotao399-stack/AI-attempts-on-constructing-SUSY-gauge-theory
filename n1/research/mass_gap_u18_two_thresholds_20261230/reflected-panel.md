# One reflected pair tests a field, and 137 readings test two current laws

Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
Adjoint overlap · [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686)
· U1.U11, U13, U18 · 31 December 2026 UTC.

[`conditional_of_dipoles`](SectorGap/Application.lean) replaces the
independent current-spin and half-multiplet hypotheses by **one real
inequality** on the ordinary lattice. It uses the same selection,
the same fermion measure and the same names for the fields. It also
uses the [derived axial square](mixed-square.md).
The inequality is a remaining physical estimate.

## What to measure

Fix the fitted trajectory, its renormalization $R$, a selection $s$
and the candidate label operations $o$ and names $n$. They are the
very same as in [the construction](SectorGap/DipoleProgramme.lean).
Set $x=(-1,0,0,0)$ and $y=(1,0,0,0)$. Use unit-integral
[profiles](SectorGap/Bumps.lean) of radius $1/(m+1)$ centered at
$x,y$. For the period and cutoff $(s.p(i),s.c(N))$, let

$$
 K(V,W)=R.\mathrm{corr}_{s.p(i),s.c(N)}
       ((V,o.\mathrm{star}(W)),(f_{m,x},f_{m,y})).
$$

The ordinary fields are centered by the exact means on that lattice.
Use the displayed order even for fermionic labels. All terms in a
reading use the same $m,i,N$. In particular the two variants of a fit
do not use separate subsequences.

[DipoleRows](SectorGap/DipoleRows.lean) defines the full finite list.
Let $B(V)_{bb'}=\sum_\mu t^\mu_{bb'}V_\mu$ use the original matrices
[`GoT.tm`](../gap_of_theory_20261227/GoT/Defs.lean).
The label $\bar\Lambda_{\beta'}$ is $\bar\delta_{\beta'}\bar\phi$.
Below $J_{\beta\beta'\alpha}=B(J_{\cdot\alpha})_{\beta\beta'}$
and $R_{\beta\beta'}=B(R)_{\beta\beta'}$.

| Rows | Target $u$ | Column $v$ |
|---|---|---|
| 24 | Rotation defect of the eight vector-spinor components of $J$ in three planes | Fixed zero |
| 3 | Rotation defect of $\phi$ as a scalar | Fixed zero |
| 12 | Rotation defect of the four components of $B(R)$ as a vector | Fixed zero |
| 2 | $\bar\delta_\alpha\phi$ | Fixed zero |
| 16 | $\bar\delta_{\alpha'}J_{\mu\alpha}$ | $\sum_\nu t^\nu_{\alpha\alpha'}(\Theta_{\mu\nu}+\tfrac12 C^1_{\mu\nu}+\tfrac14 C^3_{\mu\nu})$ |
| 8 | $J_{\beta\beta'\alpha}-\delta_\alpha R_{\beta\beta'}$ | $\tfrac43\epsilon_{\alpha\beta}\bar\Lambda_{\beta'}$ |
| 8 | $J_{\beta\beta'\alpha}-J_{\alpha\beta'\beta}$ | $2\epsilon_{\alpha\beta}\bar\Lambda_{\beta'}$ |

The improvements use $o.\mathrm{der}$, including the subtraction of
the divergence in $C^1$ and the oriented sum in $C^3$.
The rotations are the [specified lifts](SectorGap/DipolePanel.lean)
in planes $(3,2),(1,0),(3,0)$. The defect is the actual operation
on each label minus the required tensor action with the inverse
matrices on its indices. The two trace rows share one complex
coefficient $r$. A separate **real** $a$ is shared by all 16 stress
rows. Setting $a$ complex, fitting each row separately or removing
an improvement changes the test.

For a list $u$ put $D(u)=\sum_j\Re K(u_j,u_j)$ and define
$C(u,v)=\sum_jK(u_j,v_j)$. Write $f$ for the 41 fixed rows,
$(u_A,v_A)$ for the stress rows and $(u_R,v_R)$ for the last 16.
At ridge parameter $\eta=1/(k+1)$ compute

$$
 a_\eta=\frac{\Re C(u_A,v_A)}{\max(0,D(v_A))+\eta},
 \qquad r_\eta=\frac{C(u_R,v_R)}{\max(0,D(v_R))+\eta},
$$

$$
 L(u,v,z)=D(u)-2\Re(\overline z C(u,v))+|z|^2D(v),
 \qquad H_\eta=D(f)+L(u_A,v_A,a_\eta)+L(u_R,v_R,r_\eta).
$$

This costs $41+3\cdot16+3\cdot16=137$ ordered pairs, counting
repetitions. Only seven sums are used. The maxima protect the
finite denominators even in the absence of positivity.

[`Dipole.joint`](SectorGap/DipoleJoint.lean) asks that for every
$\epsilon>0$, there are arbitrarily large $k$, then arbitrarily large
$m$, then arbitrarily large $i$, then arbitrarily large $N$ such that
$H_{1/(k+1)}\le\epsilon$. Each inner choice may depend on all the
outer choices. The same tuple is used in the entire inequality.
The test must hold on **every** selection. Under the point and
reconstruction hypotheses, `joint_eventual` proves the equivalent
version using sufficiently large indices in the same nesting order.

## Why one point pair suffices

Fix an admissible reconstruction $M$ of the mixture, with the point,
translation, rotation and reflection clauses. Write $G$ for its
point functions. [`Dipole.one_reading`](SectorGap/DipoleRead.lean)
proves

$$
 G_2((x,y),(V-W,o.\mathrm{star}(V-W)))=0
 \quad\Longleftrightarrow\quad
 M.\mathrm{read}(V)=M.\mathrm{read}(W).
$$

There is no homogeneity assumption on the two labels. The argument
precedes disintegration and does not require a spectral gap.

1. The [point pairing](SectorGap/DipoleGram.lean) with one
   insertion on each side represents $G_2((x,y),(U,o.\mathrm{star}(U)))$
   as a Hilbert norm squared. A zero therefore kills every pairing
   with the left point fixed and the right point anywhere in the
   positive half space. This uses the star involution modulo null
   labels. It does not assert that an unsmeared field acts at a
   real spacetime point.
2. Translation and [uniqueness in the tube](SectorGap/DipoleOpen.lean)
   extend the zero to all pairs with the first time strictly earlier.
   For the next step, simply exchanging the two labels would change
   which one was tested.
3. Instead, [rotate the test](SectorGap/DipoleSide.lean) so the known
   vanishing half space orders the positions in coordinate 1.
   It now meets both time chambers on open sets. Extend in each
   chamber, using $(-1,1)$ to reverse the time ordering. Smoothness
   at distinct points covers equal times. The resulting label belongs
   to `pairNull`. The pinned
   [two-point separation theorem](../lattice_gap_dag_20261229/LatticeDag/Split/Separate.lean)
   gives full nullity, and rotation preserves that null space.

This is the step which turns testing a relation beside all possible
spectator fields into a single reflected value for its label defect.

## Why the finite scalar recovers all laws

At the limiting pair $K(V,W)=G_2((x,y),(V,o.\mathrm{star}(W)))$,
the [form](SectorGap/DipoleForm.lean) is Hermitian, linear in $V$
and positive. Thus $L(u,v,z)=D(u-zv)$. A zero at $\eta=0$ requires
all three nonnegative terms to vanish separately. Conversely, if
the equations hold then $C(u,v)=zD(v)$. If $D(v)=0$, all column
labels are null and $C(u,v)=0$. In that case the target rows must
themselves vanish. In the other case the ratios recover exact
coefficients. [`Model.exact_iff`](SectorGap/DipoleEstimate.lean)
proves both directions, including this singular case.

[`Point.sample_limit`](SectorGap/FinitePrice.lean) passes to the
limit of each fixed pair. The estimate is continuous at fixed
$\eta>0$. After the cutoff, volume and smearing limits, the positivity
and zero-column argument above give continuity as $\eta\to0$.
[`Dipole.convergence`](SectorGap/DipoleJoint.lean) uses the successive
filters in exactly this order. A simultaneous rate relating $\eta$
and the cutoff is neither assumed nor proved.

The three rotations suffice **only with a low-weight comparison**.
We use `ChargeSquare.weight_of_rotation` and the two torus generators
from [#2414](../overlap_charge_square_20261231/ChargeSquare/Rotation.lean)
and [the reconstruction proofs](../reconstruction_leaves_20261230/Recon/Compose/QuarterSpin.lean)
at the revisions in [replay.md](replay.md).
[`three_planes`](SectorGap/DipoleWeight.lean) works for a general
finite list with the given torus weights. The first two lifts
distinguish all 25 weights with $|l|+|r|\le3$. The third supplies the
conjugate tori needed to generate both complex groups. The discrete
phases of $(4,0)$ and $(0,4)$ coincide outside that band.
We first use the dimension-six bounds on $\phi$ and $R$ and the
[scalar and vector argument](SectorGap/DipoleVector.lean).
The now recovered half multiplet implies $J\in T.\mathrm{dim}(7)$,
so the interpolation for $J$ is independent of any assumption of
current spin.

[`Dipole.both`](SectorGap/DipoleAlias.lean) recovers exactly the
two original laws using the original names. For a previously proved
half multiplet, [`price_spin`](SectorGap/DipoleTransfer.lean) gives
the smaller 24-reading test. The chosen programme still needs its
own rotation comparison, with no use of the desired current laws.

## Placement and checks

[`DipoleSupply.same`](SectorGap/DipoleSupply.lean) proves the
equivalence at the level of the selected inputs. In the reverse
direction it first constructs separated functions and a named limit
and obtains the vacuum energy from the lattice. Thus the old universal
clause cannot pass vacuously. In the forward direction the one panel
works for every compatible reconstruction. The [stress Ward identity,
short-distance frame and other inputs](closure.md) are still required.

[check_dipoles.py](check_dipoles.py) checks the phases and the two
fits with exact Gaussian rationals on a nonorthogonal projection with
a null direction. It includes zero columns, inconsistent common
coefficients and a complex coefficient inadmissible as real. The
physical panel bound is open. See [replay.md](replay.md) for the
distinction between these tests, compilation and full kernel replay.
