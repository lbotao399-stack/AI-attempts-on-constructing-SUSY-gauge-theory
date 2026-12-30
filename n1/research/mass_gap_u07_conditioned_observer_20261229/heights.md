# Original heights at both ends of a conditioned line

Use [Pairs](pairs.md) with $p_I>0$. All estimates are on
a single draw. Let $E_i$ be the original fine whole singular
projections with heights $c_i$. Write $X,Y$ for two fine
columns, $S_0=\|X\|\|Y\|$, and set

$$
   e_{ij}(M)=\langle E_i X,M E_j Y\rangle,\qquad
   V(M)=\sum_{i,j}|e_{ij}(M)|.
$$

For ordinary arguments $v,w$ take $X=v^\dagger$ and
$Y=C^{-1}w^T$. The original identity
$E_j C^{-1}=C^{-1}E_j^T$ gives
$e_{ij}(M)=vE_i M C^{-1}(w E_j)^T$ even when $M$
mixes heights. The actual Lean charge convention is
`-charge`. See [Spectrum](Spectrum.lean) and [Legs](Legs.lean).
One can group arbitrary joint cells, choose bounded phases
per cell or entry and retain any subset of the assignments.
All these operations are dominated by $V$ before averaging.

## 1. Two ways to sum without counting the labels

For an arbitrary $M$, and for an $M$ preserving all the
heights respectively, we have

$$
 \begin{aligned}
  V(M)&\le S_0\|M\|_{\rm HS},\\
  V(M)&\le S_0\|M\| \qquad (E_i M=M E_i\ \text{for all }i).        \tag{1}
 \end{aligned}
$$

Use Cauchy–Schwarz on the products of the two projected
lengths and the block norms $\|E_i M E_j\|$. The sum of
the squared block norms is bounded by the Hilbert–Schmidt
square. For a preserving operator only the diagonal survives.
See [Resolution](Resolution.lean), [Variation](Variation.lean)
and [Diagonal](Diagonal.lean).

Although $K_I$ need not preserve the heights, $K$ does and
$\operatorname{rank}(K-K_I)\le2|I|$. The two reflections
$1-2mK$ and $1-2mK_I$ are unitary, so
$m\|K-K_I\|\le1$. Equation (1) gives

$$
     V(K_I)\le S_0(1+\sqrt{2|I|})/m.                               \tag{2}
$$

Also $K_I=K(1-U^\dagger A_I)$. Move the first $K$ onto
$X$, commuting only that operator through its height.
Use the second inequality of (1) for the identity and the
first for $U^\dagger A_I$. Apply the same estimate on the
other side by the adjoint identities of Pairs §2. Thus

$$
 V(K_I)\le\alpha_I\min\{
       \|K^\dagger X\|\|Y\|,\ \|X\|\|K Y\|\}.                     \tag{3}
$$

See [Bounded](Bounded.lean), [Conditional](Conditional.lean)
and [Dual](Dual.lean). In particular the total absolute
change on replacing the two physical rows by $v',w'$ is at most

$$
 \alpha_I\big(
      \|(v-v')D_m^{-1}\|\|w\|
       +\|v'\|\|(w-w')D_m^{-1}\|\big).                             \tag{4}
$$

Use (3) first at the left and then at the right. Charge
transpose and the contraction $1-D$ justify the two
inverse norms, including the unit height. See
[InverseRows](InverseRows.lean) and [Shift](Shift.lean).

## 2. Reading a whole word

Assume the common row action of
[Sources §§1–2](../overlap_adjoint_20261205/MovingObserver/sources.md).
On the good event its new rows have norm at most five
times the old one. The changed row times $D_m^{-1}$
has norm at most $2/h$ times the original row norm.
For one line (4) costs at most
$6(2/h) S_0\alpha_I$. In (2) the sum of the old and new
absolute values costs at most
$26 S_0(1+\sqrt{2|I|})/m$.

For a fixed Wick pairing of $d$ lines assume every product
of the two original row norms is at most $S$. If the joint
mask has modulus at most $M_0$, the sum over cells of the
absolute changes of the grouped products is at most

$$
   M_0 d\,6(2/h)S\alpha_I
       \big(26 S(1+\sqrt{2|I|})/m\big)^{(d-1)_+}.                 \tag{5}
$$

Indeed telescope, majorize the other $d-1$ factors by their
sum bounds and sum the independent labels. The result is
zero for no lines. The mask and grouping are allowed to
depend jointly on all labels and the history. Sum (5) over
the finitely many matchings in exterior order. This is an
estimate of **changes**. It keeps the same uncut occupied
pair block, normalization and contacts. See
[PairSum](PairSum.lean), [Read](Read.lean),
[Product](Product.lean) and [Support](Support.lean).
The growth in (5) is used only with a power of $a$ to spare
as in [the application](application.md).

## 3. A second moment on the whole two-height array

For $u\ge0$ put $f_i=\min(1,u c_i)$,
$H=\sum_i f_i E_i$. The native inequalities
$\|DK\|\le1$ and $D^\dagger D E_i=c_i^2 E_i$
give $\|HK\|,\|HK^\dagger\|\le u$, including at zero.
Let $V_0$ bound both
$\|HK U_I^\dagger\|,\|HK^\dagger U_I^\dagger\|$
for every positive tag. For arbitrary comparison rows
$T_I$ it suffices that

$$
      u\|T_I\|+\|(U_I-T_I)K\|_{\rm HS}\le V_0 .                    \tag{6}
$$

This follows by splitting at $T_I$, using $\|H\|\le1$
and normality of $K$. See [KineticCut](KineticCut.lean),
[Positive](Positive.lean) and [Compared](Compared.lean).

For $L=K_I$ use the decomposition

$$
    H L = H K - (H K U^\dagger) A_I .
$$

By (1), $V(H L)\le S_0(u+V_0\|A_I\|_{\rm HS})$.
The same bound holds for $V(L H)$ by adjunction. Thus with
$D_I=\sum_{i\in I} p_{I\setminus\{i\}}$ we have

$$
 \begin{aligned}
 v_I&=\sum_{i,j}\max(f_i,f_j)|e_{ij}(K_I)|,\\
 m p_I v_I^2 &\le
       8 S_0^2(u^2 m p_I+2 V_0^2 D_I),\\
 m\sum_{|I|\in b} p_I v_I^2 &\le
       8 S_0^2(u^2 m F_b+2 V_0^2 l F_{\bar b}).                   \tag{7}
 \end{aligned}
$$

Indeed $\max(f_i,f_j)\le f_i+f_j$ and the two terms put
$H$ on the indicated end. Square and apply [Pairs (3)](pairs.md),
then the parity count. [Joint](Joint.lean),
[JointCost](JointCost.lean) and [Displacement](Displacement.lean)
give the pointwise and summed statements. In particular
$g_{ij}$ may be any joint multiplier with
$|g_{ij}-g_*|\le\max(f_i,f_j)$. The change from the constant
$g_*$ is bounded in absolute value by $v_I$, even if the
choice depends on $I$. See [NativeCost](NativeCost.lean)
and [Integrate](Integrate.lean).

The same proof works with smaller nonnegative $f_i$,
including the indicator $c_i\ge1/u$ for $u>0$.
In particular (7) pays the entire array outside a
double low square. [Reconstruction](reconstruction.md)
removes additional directions **inside** that square while
keeping the original two endpoints.
