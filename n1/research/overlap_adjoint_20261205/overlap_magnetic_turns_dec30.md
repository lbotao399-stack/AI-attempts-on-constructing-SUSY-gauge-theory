# A strict loss from the original magnetic bond noise

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/35f2eb7f3fb264aafb2dac161aec0d4f4ce51ab1).
[Lean and replay](MagneticTurns/README.md).

Use the positive fourth coefficient $Q_X(f,g)$ of
[Loss §1](overlap_magnetic_loss_dec29.md) on the periodic spin torus P
with its plane 12 seam. For a site set $F$, $f$ is the full slot
family masked to $F$ and the two plus spins. Use $g$ for $G$.
The sets are disjoint. At wave $z$ and ratio $L>3$, let $r=e^z/L$.
The smooth row $A$ is the average of shifted rows $A_q$ in
[Fermion (1)](overlap_magnetic_fermion_dec29.md). We use the actual
fine links as their arguments.

## 1. Opposite rotations at a single site

Fix the finer links and one tag in the **preceding** draw of
[Stationary §1](overlap_occupied_stationary_dec24.md),
[Integrand §1](overlap_occupied_integrand_dec24.md) and
[November §7.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
Write $U$ for its output links, $y\ge0$ for its stiffness including
the inverse coupling and $p$ for the full weight with tag probability.
The vector after the finer substitution is fixed while $U$ varies.
This uses `Draw.raw`, the equality `d.input t (V,U) = V` at every
tag and link argument. A compatible repair depending on $U$ would
require a separate estimate.

Take a rotation $v\in SU(2)$ with trace $2c$ in the fundamental
representation. At a single site $x$ apply $v$ and $v^{-1}$ in turn.
Write $b,d$ for the two resulting weights with the **same** predictor.
For the original [bond price](../mass_gap_u13_actual_native_real_bond_tags_dec29/OriginalNativeBondNoise944.lean)
$s(U)=1-\operatorname{Re}\operatorname{Tr}(U)/2$, the identity
$v+v^{-1}=2c\,1$ gives
$$
 s(BvD)+s(Bv^{-1}D)-2s(BD)
 =(1-c)\operatorname{Re}\operatorname{Tr}(BD)\le2(1-c).
$$
The factors $B,D$ include the seam conjugation on an incoming bond.
For side greater than one there are eight incident bonds and no
self-loop. The product Haar law is preserved by left and right
translation on each link. Hence
$$
 8y(1-c)\le\log 2
 \quad\Longrightarrow\quad
 p^2\le e^{16y(1-c)}bd\le4bd .                                    \tag{1}
$$
See [TurnSite](MagneticTurns/TurnSite.lean).

Fix the other plus family and the ket. Write $Q(M)$ for the reading
on $M[f]$, using conjugate row coefficients as in Loss.
It is nonnegative and real linear in $M^\dagger M$.
For two increments $D,E$ with $D^\dagger D=E^\dagger E$ and $p>0$,
$$
\begin{aligned}
 \tfrac p2Q(M)+bQ(M+D)
 &=\frac{Q(pM+2b(M+D))}{2(p+2b)}
     +\frac{pb}{p+2b}Q(D),\\
 \frac{pb}{p+2b}+\frac{pd}{p+2d}-\frac p2
 &=\frac{p(4bd-p^2)}{2(p+2b)(p+2d)}\ge0 .
\end{aligned}
$$
Adding the inequality for $E,d$ gives
$$
 \tfrac p2Q(D)\le pQ(M)+bQ(M+D)+dQ(M+E).                         \tag{2}
$$
For $p=0$ this follows directly from positivity.
[TurnSquare](MagneticTurns/TurnSquare.lean) makes no division by
a vacuum or marked coefficient.

## 2. The diagonal of a shifted tile

Fix $q$. The residual $R=r1-A_q^\dagger A_q$ satisfies
$$
 R^\dagger R=rR,\qquad R_{xx}=r(1-L^{-4})1 .
$$
Indeed $A_q A_q^\dagger=r1$ and each fine endpoint occurs once
with squared weight $r/L^4$ multiplying a unitary color transport.
At fixed spin write $I$ for the three color rows of the identity
at $x$ and $M=IR$. The gauge change multiplies $A_q$ on the left
at the coarse roots and on the right by the inverse fine frame.
The left frame cancels in $R$. Thus with $U^v$ the changed links,
$$
 M(U^v)=\operatorname{Ad}(v)
 \left(M(U)+r(1-L^{-4})(\operatorname{Ad}(v^{-1})-1)I\right).
                                                                    \tag{3}
$$
See [TurnRows](MagneticTurns/TurnRows.lean) and
[TurnTile](MagneticTurns/TurnTile.lean).
The left factor preserves the reading. For $x\in F$ the other
family can be fixed, or it can be $A[g]$. In the latter case the
right frame acts trivially on $G$ and only a unitary change of
output rows remains. This is `still.rows` in
[TurnDraw](MagneticTurns/TurnDraw.lean).

Take the three rotations $v_i=c1+sB_i$ with $c^2+s^2=1$,
where $B_i$ are the three skew color matrices of the original
basis. Here $s$ denotes the real sine coefficient.
On axis $i$ the sum of the adjoint rotations by $v_i,v_i^{-1}$
equals two. On each perpendicular axis it equals $2-4s^2$.
Consequently the increments in (3) for $v_i$ and $v_i^{-1}$
have equal Grams and [TurnColor](MagneticTurns/TurnColor.lean) gives
$$
 \sum_{\substack{i\in\{0,1,2\}\\\mathrm{color\ axes}}}
  (\operatorname{Ad}(v_i)-1)^\dagger(\operatorname{Ad}(v_i)-1)
 =8s^2\,1 .
$$

## 3. Integration at two consecutive levels

Sum (2) over tags and integrate the finer links first. Write $X(U)$
for the resulting unmarked vector density. In the following integrals
$Q$ uses $X(U)$ and the same other family at $U$.
The three terms on the right of (2) now have identical integrals
in $U$ by (3) and Haar invariance. Their integrability follows from
continuity of the row families on compact link space and integrability
of $X$. Summing over the three axes gives
$$
 4s^2r^2(1-L^{-4})^2\int Q(I)\le9\int Q(M).
$$
Outside $F$ the left side vanishes. Sum over all sites and spins.
By $R^\dagger R=rR$ and linearity in the Gram,
$$
 \tfrac49s^2r^2(1-L^{-4})^2\int Q(1)
 \le\int Q(R)=r\left(r\int Q(1)-\int Q(A_q)\right).
$$
For $c=0$ when $8y\le\log 2$ and
$c=1-(\log 2)/(8y)$ otherwise, set
$$
 \eta(y)=1-\tfrac49(1-c^2)(1-L^{-4})^2 .
$$
Then (1) holds, $5/9\le\eta(y)<1$ and
$\int Q(A_q)\le r\eta(y)\int Q(1)$.
The difference between the placement mean of $Q(A_q)$ and $Q(A)$
is the mean of $Q(A_q-A)$, which is nonnegative.
Apply the estimate with other family $A[g]$, interchange the
two paired families, then apply it with fixed other family $f$.
The result uses one common law throughout,
$$
 \int Q_{X(U)}(A[f],A[g])\,dU
 \le r^2\eta(y)^2\int Q_{X(U)}(f,g)\,dU .                           \tag{4}
$$
The proof is in [TurnLaw](MagneticTurns/TurnLaw.lean),
[TurnSum](MagneticTurns/TurnSum.lean) and
[TurnProjection](MagneticTurns/TurnProjection.lean).

The current draw also uses the raw fine argument. Integrating its
output links sums the tag masses to one at each $U$. Keep only the
required output slots. Under the endpoint condition of Loss §1 the
removed readings are nonnegative. This proves the bound for
the actual step in [TurnRaw](MagneticTurns/TurnRaw.lean).

## 4. The signed sum in the original mass units

Use integration order $0\le i<N$, the masks of Loss §3 with
$W\ge0$, and `interiorSafe` at $(2+3W)/n$ for terminal side $n$.
Require the product of the two closed test supports to be off the
period diagonals. Each descendant lies where its own test is at
least $\delta/2$ with $\delta=m^{-8}/8$ and mesh side $m>2$.
Thus the two masks are disjoint. Write $y_i$ for the output
noise strength of step $i$, $Q_i$ for the integrated trace and
$z_i$ for its wave. Set
$$
 \eta_i=
 \begin{cases}
 \eta(y_{i-1}),&0<i,\ i+1<N,\\
 1,&\text{otherwise}.
 \end{cases}
 \qquad
 Q_{i+1}\le (e^{z_i}\eta_i/L)^2 Q_i.                               \tag{5}
$$
The first step has no preceding draw. The last bound must also work
at a held output, so we use the uncorrected norm and the final
ceiling there. This includes depths one and two.
[TurnHistory](MagneticTurns/TurnHistory.lean) and
[TurnReturn](MagneticTurns/TurnReturn.lean) use (5) with the actual
compensation. With the scalar eigenvalues $\lambda_i$ of
[Pair (2)](../mass_gap_20261227/gap_twisted_pair_dec27.md)
the exact condition for `calibrated` at this rate is
$$
 \sum_{\substack{0\le i<N\\\mathrm{integration\ steps}}}
 (z_i+\log\lambda_i+\log\eta_i)\le B .                             \tag{6}
$$
No lower bound on a measured defect is an input to (5).

For $y>0$ let $v=1-c=\min(1,(\log 2)/(8y))$. By
$\exp(-u)\le1-u+u^2/2$ for $u\ge0$, with
$u=8v(1-L^{-4})^2/9$, one has
$$
 e^{-u}\le1-u+\tfrac49 v^2(1-L^{-4})^2=\eta(y).
$$
The exponential inequality follows by multiplying by
$e^u\ge1+u+u^2/2$. Conversely $\log\eta\le\eta-1$.
Substituting the two branches of $v$ gives
$$
 0\le\log\eta(y)+\frac{\log 2}{9y}(1-L^{-4})^2
 \le\frac{(\log 2)^2}{144y^2}(1-L^{-4})^2 .                       \tag{7}
$$
On the clipped branch the upper inequality reduces to
$(1-(\log 2)/(8y))^2\ge0$.
If $y_{i-1}\ge a(N-i)$ with a common $a>0$ on the interior steps,
then $1/k^2\le2/k-2/(k+1)$ for each $k\ge1$ gives
$$
 0\le
 \sum_{\substack{0<i,\ i+1<N\\\mathrm{integration\ steps}}}
 \left(\log\eta_i+\frac{\log 2}{9y_{i-1}}(1-L^{-4})^2\right)
 \le\frac{(\log 2)^2}{72a^2}(1-L^{-4})^2 .
                                                                    \tag{8}
$$
Thus the exact price and the price using only the displayed
inverse-strength term have equivalent uniform upper boundedness.
See [TurnPrice](MagneticTurns/TurnPrice.lean).

## 5. Return to the magnetic pair

Assume the original Taylor history with raw rows, `StableMesh` with
stencil budget at least three, and `unmarkedAt` of
[Comparison §3](overlap_magnetic_comparison_dec29.md) at one field
of the radius $n^{-4}$ patch. For terminal spacing $a_0$, source
factor $h$, positive vacuum integral, even microscopic side and
$y_{N-1}\le y$, (6) and the last-step cancellation of Loss §4 yield
$$
 \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}
 >2e^{-8yn^4}\left(a_0^4h^{-2}(\delta/2)e^{-B}\right)^2 .
$$
Divide by $[(na_0)^4m^{-4}]^2$ for the two physical volumes.
Given `localTest` on the same boxes, recurrence of these bounds
with common $B,W,y$ in the cutoff-first filter gives a real,
strictly positive limiting scalar, with a non-strict lower bound.
[TurnLimit](MagneticTurns/TurnLimit.lean) and
[TurnSector](MagneticTurns/TurnSector.lean) give the corresponding
conditional sector implication.

Uniform (6) on the fitted history, the unmarked estimate for the
same rows, physical identification and the sector and field inputs
of [U1](../mass_gap_formal_20261227/COMPLETION.md) remain open.
In particular, changing the noise stiffness also changes the wave
calculation. Equation (8) alone cannot supply (6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
