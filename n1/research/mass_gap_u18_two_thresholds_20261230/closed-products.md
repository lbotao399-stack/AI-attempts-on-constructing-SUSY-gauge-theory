# The sixteen ordered charge products

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· U1.U11 in the selected U18 sector · original adjoint overlap

## Exact scope

[Charges.reconstructed](SectorGap/PhysicalCharges.lean) takes
`h : GoT.SYM T` to `Charges.Reconstructed T`. Its conclusion uses
only the physical theory's generators, vacuum and Hilbert space.
In particular there is no hypothesis of a positive gap in this
implication. The result is **conditional on the reconstructed SYM
theory**. Establishing the SYM assumptions on a common selected
lattice history remains essential for U11 and its dependencies
U06 and U10.

The previous [four-charge result](supercharges.md) identified the
common domain of the four closed charges and proved the algebra on
smooth vectors. The additional assertion here concerns compositions
of the closed operators. A vector in the first common domain need
not be in this second domain. No individual product is asserted to
have the same maximal domain as the common intersection.

## What the operators are

Write $D=T.U.\mathrm{smooth}$, $H=P_0$ and take the four lower
momenta on $D$ to be $(P^{\rm GoT}_0,-\mathbf P^{\rm GoT})$.
With $\epsilon_{01}=1=-\epsilon_{10}$ and $a=T.a$, put
$$
 Q_i=\sqrt{2/a}\sum_j\epsilon_{ij}Q^{\rm GoT}_{b,j},\qquad
 \bar Q_i=-\sqrt{2/a}\sum_j\epsilon_{ij}Q^{\rm GoT}_j,\qquad
 R_i(z)=zQ_i+\bar z\bar Q_i .
$$
These formulas are the definitions of `original` and `realOp`.
The equalities `actual` and `charge_eq` use equality of the two
smooth submodules and identify the partial linear maps, including
their domains. On the Hilbert space use their adjoints. The
[invariant projection argument](SectorGap/Essential.lean) makes
these the unique self-adjoint closures. In the following formulas
$R_{i,b}$ denotes this closure for $z_b=1,\mathrm i$.

For $y_{i,b}=R_{i,b}x$, put $Z_{i,b,j,c}=R_{j,c}y_{i,b}$ with
**this order**. Existence of every graph entry, first and second,
is equivalent to $x\in\operatorname{dom}\overline H$. There all four
closed momenta exist. Write $p_\mu=\overline P_\mu x$,
$B_{00}=p_0+p_3$, $B_{11}=p_0-p_3$,
$B_{01}=p_1-\mathrm i p_2$, $B_{10}=p_1+\mathrm i p_2$.
Then
$$
 Z_{j,c,i,b}+Z_{i,b,j,c}
 =2z_b\overline{z_c}B_{ij}+2z_c\overline{z_b}B_{ji},
 \qquad
 \sum_{i,b,j,c}\|Z_{i,b,j,c}\|^2=64\|\overline H x\|^2.
$$
The common kernel of the four $R_{i,b}$ is the complex line through
$T.\Omega$. In particular the vacuum belongs to all four domains
and all four operators kill it.

## Every nonzero real combination has the same kernel

For any $z\in\mathbb C^2$ form $R(z)=R_0(z_0)+R_1(z_1)$ on
$D$ first. The physical operator `realSpinor` uses this domain.
Its closure is self-adjoint. For **every** $z\ne0$,
$$
 \ker\overline{R(z)}=\mathbb C\Omega.
$$
Membership in the other charge domains or in the energy domain
is not an assumption. This is the `single` field of `Reconstructed`.

First work on $D$. The [anticommutator](SectorGap/SpinorKernel.lean)
of $R(z)$ with $Y=R_j(w)$ is a linear combination of momenta.
It commutes with $R(z)$, so $R(z)^2Y=YR(z)^2$. If $R(z)v=0$,
symmetry gives $\|R(z)Yv\|^2=0$. In particular $Yv$ is orthogonal
to the range of $R(z)$ on $D$.

Let $B_0(t)$ and $B_1(t)$ be respectively the upper and lower unit
triangular spin matrices with off-diagonal entry $t\in\mathbb R$.
Fix $j$ and put $u_t=U(B_j(t)^{-1})v$. Both terms use the same
Lorentz action on the original Hilbert space. The alternating
tensor in the spin conversion gives
$$
 U(B_j(t)^{-1}) R(z)v
   = R(z)u_t - t R_j(z_{1-j})u_t .
$$
This is [shear_action](SectorGap/SpinorTurn.lean), including the
conjugate transformation of the barred charge. Take $Y=R_j(z_{1-j})$.
For $t>0$ we have $\langle Yv,Yu_t\rangle=0$. Move $Y$ to the
left before passing to the limit. Strong continuity gives
$\langle Y^2v,v\rangle=0$. Thus $Yv=0$. For a nonzero coefficient
$w$, $R_j(w)v=0$ forces both chiral components at $j$ to vanish
by the positive diagonal anticommutator. Use either nonzero entry of
$z$ and then $R(z)v=0$ to obtain both components at both indices.

For $x$ in the single closed kernel, use the [reducing cuts](SectorGap/SingleKernel.lean).
Each $J_nx$ is smooth and killed by $R(z)$. Hence it lies on the
vacuum line by the common-kernel argument below. Strong convergence
then proves the claim. The reverse inclusion follows on $D$.
There is no positive lower bound on a single charge in this argument.
The spin transformation law matters, since an isolated lightlike
matrix block may have a zero direction at positive energy.

## Proof and domain checks

1. **Momenta.** For each $j$ the symbol $p_j/p_0$ on the future
   cone is bounded by one and is set to zero at the apex and off the
   cone. Multiplying it by the bounded cutoff symbol for $P_0$
   gives the one for $P_j$. This identity and the common energy
   projections $J_n$ give $\|P_jv\|\le\|Hv\|$ on $D$.
   [ClosedMomentum](SectorGap/ClosedMomentum.lean) proves that
   $x$ lies in the $j$-th adjoint domain exactly when
   $\sup_n\|P_jJ_nx\|<\infty$. The forward direction follows from
   $P_jJ_nx=J_n\overline P_jx$. For the converse, test the symmetric
   generator against the convergent approximants $J_nx$ in the
   defining functional of the adjoint. This also proves that all
   components exist on the Hamiltonian domain.
2. **Second moment on the core.** The two squares at fixed spin sum
   to twice the mixed anticommutator. Taking the spin trace gives
   $\sum_{i,b}R_{i,b}^2=8H$ on $D$. Symmetry and the translation
   commutators then imply
   $$
     \sum_{i,b}\operatorname{Re}\langle R_{i,b}v,H R_{i,b}v\rangle
     =8\|Hv\|^2 .
   $$
   This step in [SecondCost](SectorGap/SecondCost.lean) uses no
   commutation of two unbounded closures away from the core.
3. **Both inclusions.** For $x\in\operatorname{dom}\overline H$,
   Cauchy–Schwarz bounds the first energy form of $J_nx$ uniformly,
   giving the four $y_{i,b}$ by [ChargeDomain](SectorGap/ChargeDomain.lean).
   The second identity bounds each nonnegative first energy form of
   $J_ny_{i,b}=R_{i,b}J_nx$. Apply the same domain criterion again.
   Conversely if every $Z$ exists, contracting it by $J_n$ gives
   the actual product at $J_nx$. Thus $64\|HJ_nx\|^2\le\sum\|Z\|^2$,
   which puts $x$ in the adjoint domain of $H$. Strong convergence
   gives equality in the limit, with the factor 64. This is
   [ProductDomain](SectorGap/ProductDomain.lean).
4. **Algebra.** Apply $J_n$ to each entry of the proposed vector
   equation. Both sides are evaluations on the common smooth vector
   $J_nx$. The core anticommutator proves their equality for every
   $n$. Strong convergence proves [the closed identity](SectorGap/ClosedAlgebra.lean).
5. **Kernel without a gap.** If all charges annihilate $x$, then
   $Z=0$ and the cost identity gives $\overline Hx=0$.
   The first moment of each energy band kills $J_nx$, so
   `JointSpectrum.cut_kernel` gives $J_0J_nx=J_nx$.
   Pass to the limit and apply the invariant-vacuum projection
   theorem. Conversely the core charges kill the vacuum, hence its
   whole line. [ChargeKernel](SectorGap/ChargeKernel.lean) uses no
   spectral interval of positive length here.

The [registered comparison](SectorGap/Application.lean) includes the
same result on the actual returned model. The raw verification driver
checks the proof dependencies of `Charges.reconstructed` separately
and rejects the native or registered gap theorem in that closure.

## Checks of signs and domains

[check_products.py](check_products.py) uses two fermionic
annihilation matrices on the exterior algebra in dimension two.
For Gaussian integer $K$ it takes $Q=2K a_{\rm CAR}$,
so the bispinor is $2KK^*$. The tests include the apex,
lightlike and timelike blocks, imaginary off-diagonal entries and
the physical adjoint sign. The cases are finite checks.

A direct sum illustrates the domain issue. Rescale one fixed
positive-energy block in each summand so that $H_j=2^j$ and take
$\|x_j\|^2=4^{-j}$, $j\ge1$. The first total cost is
$8\sum_j2^{-j}<\infty$, whereas the second is
$64\sum_j1=\infty$. This explains why the common domain in the
second statement cannot be replaced by just the first one.

[Reproduction and proof status](replay.md). Li Botao, operator.
OpenAI Codex GPT-6, AI author. 31 December 2026 UTC.
Independent scientific review pending.
