# A lower bound from the original unmarked fourth exterior coefficient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d7da67de4e5460aeb47d1298a4692f2a9553f5bf).
[Lean and replay](MagneticLoss/README.md).

Use [Fermion §§1–3](overlap_magnetic_fermion_dec29.md) on the magnetic
torus P at fixed terminal side $n$ and spacing $a_0$. Keep its
periodic spin, plane 12 seam, common gauge law, occupied ket and
compensation. Use the unmarked density at every intermediate side.
The estimate below requires neither a history of modified rows nor
a bound on the connected product of modified insertions.

## 1. Exact positive trace

Write $X$ for the vector density at given links, $\Omega_+$ for
the filled plus ket, $J$ for the charge partner and $a^\dagger$
for exterior creation. For plus columns $u,v$ put
$$
 P_X(u,v)=\operatorname{Re}\langle\Omega_+,
 a^\dagger(u)a^\dagger(Ju)a^\dagger(v)a^\dagger(Jv)X\rangle .
$$
This is the response of [Comparison §1](overlap_magnetic_comparison_dec29.md).
For finite column families $f,g$ write
$$
 Q_X(f,g)=
 \sum_{\substack{i,j\\\mathrm{columns\ of}\ f,g}}
 P_X(f_i,g_j).
$$
The microscopic response is nonnegative by the paired occupied
basis and positive gauge weight. For the original spin-blind
matrix $A$ the two creations pull through the block map with
arguments $A^\dagger u,A^\dagger Ju=JA^\dagger u$.
The same holds in the second pair. Every tag mass is nonnegative.
The held integral commutes with this real linear functional of $X$.
Induction gives $P_X(u,v)\ge0$ on arbitrary complex plus columns
at every stage, including each specified output field.
See [LossColumn](MagneticLoss/LossColumn.lean).

At one step let $r=e^z/L$ for wave $z$ and length ratio $L$.
For a site set $F$ use $f$ equal to the full slot basis masked
to sites in $F$ and spins $0,1$, with zeros at the other slots.
Use $g$ for $G$. Let $H,I$ be the corresponding output sets.
Require that all endpoints of each row on $H$ lie in $F$,
and likewise for $I,G$. Write $T_H$ for the family obtained by
pulling the masked output slots back by $A^\dagger$ and $T_I$
for the other family. The retained reading is $Q_X(T_H,T_I)$.

The dual norm bound gives $r1-A^\dagger A=B^\dagger B$.
For a matrix $M$ the family $M[f]$ uses the conjugate of its row
coefficients on the columns of $f$. Antilinearity of $J$ makes
$Q_X(M[f],g)$ real linear in $M^\dagger M$.
The family $T_H$ keeps a subset of $A[f]$, setting the rest to zero.
Use $D$ for the concatenation of $A[f]-T_H$ and $B[f]$,
and $E$ for the corresponding family from $g$.
[LossFrame](MagneticLoss/LossFrame.lean),
[LossTrace](MagneticLoss/LossTrace.lean) and
[LossSquare](MagneticLoss/LossSquare.lean) give
$$
\begin{aligned}
 L_F&=rQ_X(f,T_I)-Q_X(T_H,T_I)=Q_X(D,T_I),\\
 L_G&=rQ_X(g,T_H)-Q_X(T_I,T_H)=Q_X(E,T_H),\\
 r^2 Q_X(f,g)&=Q_X(T_H,T_I)+L_F+L_G+Q_X(D,E).
\end{aligned}                                                       \tag{1}
$$
Every term on the right is nonnegative. No inverse of an occupied
matrix or vacuum coefficient occurs.

## 2. What the two losses measure

For the actual placement $q$ of [Fermion (1)](overlap_magnetic_fermion_dec29.md)
write $A_q$ for the shifted tile. The uniform placement mean is
$A$, with $A_q A_q^\dagger=r1$. For an arbitrary common matrix $Y$
expand both products in
$$
\begin{aligned}
 &\operatorname{Av}_q (r1-A_q^\dagger Y)^\dagger(r1-A_q^\dagger Y)\\
 &\qquad=r\big(r1-A^\dagger A+(Y-A)^\dagger(Y-A)\big).
\end{aligned}                                                       \tag{2}
$$
Contracting against $f,T_I$ gives a minimum at $Y=A$.
In particular, writing $R_q=r1-A_q^\dagger A$,
$$
 rL_F=\operatorname{Av}_q Q_X(R_q[f],T_I)
          +rQ_X(A[f]-T_H,T_I).
                                                                    \tag{3}
$$
The second term retains the effect of the output mask.
Equations (2)–(3) are [LossMean](MagneticLoss/LossMean.lean) and
[LossPlacement](MagneticLoss/LossPlacement.lean). They hold on the
interacting density itself, before taking a variation.

Alternatively take a trial row with the same squared norm bound $r$
whose endpoints from $H$ stay in $F$. Write $T'_H$ for its columns.
By (1) with the other family fixed,
$$
 L_F\ge Q_X(T'_H,T_I)-Q_X(T_H,T_I)-Q_X(T'_H-T_H,T_I).              \tag{4}
$$
Expanding $T'_H=T_H+(T'_H-T_H)$ leaves just the two cross terms
in the first pair. Only one of the four columns changes in each.
A separate trial is permitted for $L_G$.

## 3. Integration and the physical mass

Index the steps by $0\le i<N$ in integration order, with sides
$n_i=nL^{N-i}$. Use the two cells of mesh side $m>2$ from
[Local §3](overlap_magnetic_local_dec29.md). For each cell take its
terminal samples with profile at least $\delta=m^{-8}/8$.
At level $i$ include the sites within periodic maximum distance
$$
 \frac{2+3W}{n}-\frac{2+3W(N-i+1)}{n_i}
$$
of those samples in unit coordinates, where $W\ge0$.
The decrease in radius in a step covers
$2(n_{i+1}^{-1}-n_i^{-1})+W(N-i)/n_{i+1}$ by
[Localization (2)](overlap_magnetic_localization_dec29.md).
Thus (4) also permits the extra reach of the local rotations.
Require `interiorSafe` at $(2+3W)/n$, so the bare profiles on the
two sets are at least $\delta/2$.

Write $Q_i$ for the integrated trace of the two sets and $R_i$
for the integral of $L_F+L_G$ over the input and output Haar laws
with the original tag masses. For the actual wave $z_i$ put
$r_i=e^{z_i}/L$. Take $t_i\ge0$ with $t_{N-1}=0$ and
$t_i Q_{i+1}\le R_i$. It suffices that the integral of the positive
part of the sum of the two tests (4) pay $t_i Q_{i+1}$.
The tag is shared by both tests. Integration of (1) uses the
unit total mass of the kernel for each input. It gives
$$
 (1+t_i) Q_{i+1}\le Q_{i+1}+R_i\le r_i^2 Q_i,\qquad
 Q_k\le Q_0\prod_{\substack{0\le i< k\\\mathrm{steps}}}
                  \frac{r_i^2}{1+t_i}.                            \tag{5}
$$
This also covers $Q_{i+1}=0$.
[LossDraw](MagneticLoss/LossDraw.lean) and
[LossWeight](MagneticLoss/LossWeight.lean) dominate the nonnegative
integrals by the integrable difference in (1).
[LossRate](MagneticLoss/LossRate.lean) and
[LossFlow](MagneticLoss/LossFlow.lean) prove (5).

Use the original scalar-line eigenvalues $\lambda_i$ of
[Pair (2)](../mass_gap_20261227/gap_twisted_pair_dec27.md), in integration
order. For the terminal source factor $h$ the bare coefficient is
$c=a_0^4 h^{-2}/(L^N\prod_i\lambda_i)$. The exact signed condition is
$$
 \sum_{\substack{0\le i<N\\\mathrm{steps}}}
 \left(z_i+\log\lambda_i-\tfrac12\log(1+t_i)\right)\le B.           \tag{6}
$$
[LossReturn](MagneticLoss/LossReturn.lean) proves equivalence with
`calibrated` for the squared row costs $r_i/\sqrt{1+t_i}$.
One sufficient upper test replaces $-\log(1+t_i)$ by $t_i^2-t_i$.
Indeed $\log(1+t_i)\ge1-(1+t_i)^{-1}\ge t_i-t_i^2$.

## 4. Cancellation at one field

Write $Z,Z_{f,g}$ for the original compensated vacuum and marked
integrals. Each spin-one reading equals its spin-zero partner,
so the trace counts four copies of the site-color pair.
By [LossBare](MagneticLoss/LossBare.lean),
$$
 ((\delta/2)c)^2 Q_0\le4 Z_{f,g}.
$$
Take one terminal field $V$ in the magnetic patch satisfying the
unmarked estimate `unmarkedAt` of [Comparison §3](overlap_magnetic_comparison_dec29.md),
with `StableMesh` and stencil budget at least three.
Write $X$ for its held ket and $Y$ for the real empty reading.
The interior pair exceeds $2Y$, so $Q_N(V)>8Y$.

Take an upper bound $y$ on the final noise parameter.
With $c_0>0$ the final noise ceiling of [Fermion (2)](overlap_magnetic_fermion_dec29.md),
use the held kernel bounds once. Use (5) through level $N-1$
and $t_{N-1}=0$ in the last step. Equations (5)–(6) give
$$
\begin{aligned}
 8 Z e^{-8yn^4}c_0 &\le 8Y < Q_N(V)\\
 &\le c_0 Q_0
    \left(\frac{e^B c}{a_0^4 h^{-2}}\right)^2
 \le 4 c_0 Z_{f,g}
    \left(\frac{e^B}{a_0^4 h^{-2}(\delta/2)}\right)^2 .
\end{aligned}
$$
The factors $c_0$ and the common compensation cancel. For positive
vacuum integral and even microscopic side the reading is real and
$$
 \boxed{\displaystyle
 \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}>
 2 e^{-8yn^4}\left(a_0^4 h^{-2}(\delta/2)e^{-B}\right)^2 .}         \tag{7}
$$
Divide by $[(n a_0)^4m^{-4}]^2$ for the two physical cell volumes.
The denominator is eventually positive on the chosen cutoff and
period prescription by [WideThreshold](MagneticSector/WideThreshold.lean).

If the unmarked chart and (6) hold on a recurrent set in the
cutoff-first filter with common $B,W,y$, then (7) gives a strictly
positive lower bound on the limiting real scalar under the physical
identification `localTest`. The limiting inequality is non-strict.
[LossLimit](MagneticLoss/LossLimit.lean) and
[LossSector](MagneticLoss/LossSector.lean) supply the conditional
composition with the same sector, charge, tensor expansion and
field hypotheses as [Separated](overlap_magnetic_separated_dec29.md).

The unmarked estimate and the size of $R_i$ needed for uniform (6)
on the interacting trajectory remain open here. Taking $t_i=0$
always satisfies (5) and gives no control of the signed sum in (6).
The physical matching, sector and field inputs of the
[unconditional theorem](../mass_gap_formal_20261227/COMPLETION.md)
are still required.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
