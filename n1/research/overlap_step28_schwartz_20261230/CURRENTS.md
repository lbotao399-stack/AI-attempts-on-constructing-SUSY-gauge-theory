# The two current coordinates in Step 25

[Four-loop current](CLOVER.md) · [Breaking criterion](BREAKING.md) · [Construction](CONSTRUCTION.md) · [Five readings](CHANNEL.md) · [Reflected pair](REFLECTED.md) · [Verification](VERIFY.md) · [Current direction](MIXING.md)

For each output chirality the six quarter-turn equations on the
actual $8\times24$ array have complex rank **190** and nullity **2**.
There is a direct inverse to the map taking two coefficients to an
intertwiner. An invertible equivariant normalization on the 24 inputs
acts by two nonzero scalars. These conclusions are finite-dimensional
theorems. They require no limit hypothesis.

The conventions below are those of the
[exact equation generator](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/940741fc4eb3152922b31395247ea175e3c2ee2a/n1/research/native_referee_source_packet110_20261230/check_actual_Paper_current_cube_Hom851.py).
The Lean proof works directly over $\mathbb C$ with
[`Paper.gamma`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Step02.lean).
It gives an independent argument for the dimension, without any
rank computation in finite characteristic. The namespace is
`ChargeLimit.Cube`.

## Precise linear system

Write $P_c$ for either block projection, onto spin rows $0,1$ or
$2,3$. For $i<j$ let $\pi$ exchange $i,j$ and put $\epsilon_i=-1$,
$\epsilon_u=1$ otherwise. Use

\[
 R e_u=\epsilon_u e_{\pi u},\qquad
 D=1+\gamma_i\gamma_j,\qquad
 X=(\wedge^2 R)\otimes D,\qquad
 Y=R\otimes D|_{P_c}.
\]

The omitted spin factor $1/\sqrt2$ cancels. The basis of $\wedge^2$
uses increasing index pairs. [`exterior_minor`](ChargeLimit/CubeMinor.lean)
identifies its signed permutation entry with the literal minor
$R_{ru}R_{sv}-R_{rv}R_{su}$. For a matrix $C$ the map in
[`system`](ChargeLimit/CubeSystem.lean) is $C\mapsto(YC-CX)_{i<j}$.
The domain has dimension $8\cdot24=192$ and the codomain has dimension
$6\cdot192=1152$.

Equivalently work with $4\times4$ blocks $A_{\mu rs}$ skew in $r,s$,
with zero diagonal and $P_cA=A$. The independent entries are $C$.
[Compression and alternating extension](ChargeLimit/CubeUnpack.lean)
are proved inverse. [`Rows.compress`](ChargeLimit/CubeEquations.lean)
identifies each matrix equation with

\[
 D A_{\mu rs}=\epsilon_\mu\epsilon_r\epsilon_s
              A_{\pi\mu,\pi r,\pi s}D .
\]

This specifies the proper signed rotations used here. A reflection
reversing orientation need not preserve a single output chirality.

## Proof of the dimension

1. [`turn_gamma`](ChargeLimit/CubeTurn.lean) proves
   $D\gamma_u=\epsilon_u\gamma_{\pi u}D$. Define
   $B_{\mu rs}=A_{\mu rs}\gamma_\mu\gamma_s\gamma_r$.
   [`reduce_move`](ChargeLimit/CubeKernel.lean) cancels the signs,
   giving $DB_{\mu rs}=B_{\pi\mu,\pi r,\pi s}D$. The change of
   variables has the inverse right multiplier $\gamma_r\gamma_s\gamma_\mu$.
2. Apply the turn twice. Since $D^2=2\gamma_i\gamma_j$,
   $B_{\mu rs}$ commutes with every even pair product.
   [`CubeCenter`](ChargeLimit/CubeCenter.lean) uses just three.
   The products $01,23$ are diagonal with entries
   $(i,-i,i,-i)$ and $(-i,i,i,-i)$. Their joint eigenvalues
   distinguish all four coordinates. The product $02$ connects
   rows $0,1$ and $2,3$ within the two blocks. Consequently
   [`Central.scalar`](ChargeLimit/CubeScalar.lean) gives
   $B_{\mu rs}=b_{\mu rs}P_c$.
3. The scalar is unchanged by all simultaneous transpositions
   and by interchanging $r,s$. The second statement uses the
   skewness of both $A$ and the reversed gamma pair.
   [`Current.cases`](ChargeLimit/CubeOrbit.lean) gives two values
   when $r\ne s$. Call them $a$ when $\mu$ is in the pair and
   $b$ otherwise. Representatives are $(0,0,1)$ and $(2,0,1)$.
4. On unequal indices put
   $S_{\mu rs}=P_c\gamma_r\gamma_s\gamma_\mu$ and
   $T_{\mu rs}=P_c\gamma_\mu\gamma_r\gamma_s$. Set both diagonals
   to zero. [`CubeCurrents`](ChargeLimit/CubeCurrents.lean) proves
   the intertwining laws. Now $T=-S$ inside the pair and $T=S$
   outside it. Hence $A=zS+yT$ with

\[
 z=(b+a)/2,\qquad y=(b-a)/2 .
\]

[Classification and uniqueness](ChargeLimit/CubeClassify.lean)
give a [linear equivalence](ChargeLimit/CubeRank.lean) with
$\mathbb C^2$. Transport through compression and rank-nullity yield
[`nullity` and `rank`](ChargeLimit/CubeSystem.lean) for the actual
matrix system.

## Why the normalization cannot mix the currents

Let $\Pi A$ have entries $\frac14\gamma_\mu\sum_\nu\gamma_\nu A_{\nu rs}$.
For $T$ all four terms in the sum are equal. For $S$ the two terms
inside the pair change sign. The Lean proof verifies
[the contractions](ChargeLimit/CubeTrace.lean) and
[$\Pi^2=\Pi$, $\Pi S=0$, $\Pi T=T$](ChargeLimit/CubeProject.lean).
On the compressed entries this is
[left multiplication by an eight-dimensional matrix](ChargeLimit/CubeCompressedTrace.lean).
It therefore commutes with precomposition by every input matrix.

Suppose $Z^c$ on the 24 coordinates is invertible and commutes with
each of the six $X$ matrices above. Precomposing an intertwiner by
$Z^c$ gives an intertwiner. The two one-dimensional eigenspaces of
$\Pi$ are preserved. Invertibility excludes zero on either line.
[`Equivariant.diagonal`](ChargeLimit/CubeScales.lean) proves

\[
 S Z^c=s_c S,\qquad T Z^c=t_c T,\qquad s_ct_c\ne0 .
\]

The actual two current matrices in this formula use a factor two
when the input is stored on increasing pairs. [`actual`](ChargeLimit/CubeActual.lean)
checks the factor at the level of the Grassmann observable by
summing over both orientations. In particular applying the matrix
$Z^c$ to the [24 literal clover coordinates](ChargeLimit/CubeField.lean)
first gives the current $J(zs_c,yt_c)$ at that chirality.

## Exact boundary of the application

[`Calibration`](ChargeLimit/CubeAligned.lean) requires one sequence
of invertible equivariant matrices and the two separate, countably
tested [comparisons of fixed two-point profiles](CLOVER.md) for $S,T$.
It does not assume scalar normalizers, equality between the scalars
of opposite chiralities, convergence rates or bounded normalizers.
Under ordinary ordered two-point convergence, `Calibration.both`
then supplies the comparison for every fixed $z,y$.

[`Calibration.first_iff` and `Calibration.all_orders`](ChargeLimit/CubeBridge.lean)
allow this normalized current in the one-sided test of the
construction, including the case of different chiral normalizers.
The actual current and the test use the same matrix sequence for all
profiles. Existence of such a calibration along the physical curve
and the bound on the resulting breaking remain analytic requirements.

The [separated free calculation](REFERENCE.md) gives an explicit
spin and spectator for the second divergence, and proves how to
use a nonzero reading for both versions of the lattice current.
[Normalization at orders two and three](NORMALIZATION.md) treats
the common coefficients of the resulting physical laws.
