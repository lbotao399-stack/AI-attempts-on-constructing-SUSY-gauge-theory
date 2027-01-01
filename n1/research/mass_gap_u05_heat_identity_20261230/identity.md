# Identification at fixed links

Use the [filled state](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_twisted_vacuum_20261230/Ket.lean),
the [paired field](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/Column.lean)
and the [prepared reading](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/Prepared.lean).
Here $2p=12n^4$, the first two spin components are occupied, $a$
is removal, $b=Ja^\dagger$, and $\Gamma$ is positive on the
occupied spin space. Use $P_\pm=(1\pm\Gamma)/2$. The columns are

$$
F=i(a+b),\qquad X=i(P_-a+P_+b),\qquad Y=F-X .
$$

For the filled state on the right, $X$ annihilates it. On the
left, $Y$ vanishes. Both columns anticommute with themselves and
$\{X_i,Y_j\}=C_{ij}$ in the charge convention used by the original
Berezin functional. The $i$ in each field is important.

## Moving the fields

Write $V$ for the corner projector, $Q(H)=\sum H_{ij}a_i^\dagger a_j$
and $A,B$ for the pair operators `initial` and `insertion`. Keep
the order

$$
K_0=e^{uQ(H)}e^A V,\qquad K_m=e^{mB}K_0 .
$$

The [pair equation](PairEquation.lean) transports $a,b$ with
$e^{uH},e^{-uH}$ respectively. The proof uses $H^T J=JH$.
The initial pair operator identifies their columns on the initial
ket. Thus $aK_0=e^{2uH}bK_0$. With $R=e^{2uH}(1+e^{2uH})^{-1}$,
[polarization](Polarization.lean) gives $RFK_0=iaK_0$. Projecting
yields $YK_0=D_u FK_0$, with
$D_u=(1+\Gamma(2R-1))/2$. Only the positive logistic denominator
is needed.

Let $m<1$, $r=\sqrt{1-m}$, $F_r=rX+r^{-1}Y$ and
$S=mI+(1-m)D_u$. [Moving through the mass operator](MassEquation.lean)
gives

$$
r^{-1}Y K_m=S F_r K_m .
$$

The term $Y+mX$ produced in this calculation is what changes the
kernel to $S$. Rescaling the final integral by a mass-dependent
constant would miss this relation.

## Why no sector is lost

Consider the functional $L(P)=\langle P(F_r)K_m\rangle$. The
[dual columns](DualRows.lean) $r^{-1}CY$ anticommute against
$F_r$ to the identity and annihilate the bra. Moving a dual column
across a word $w$ and an extra generator $b$ absent from that word
gives, in the fixed slot enumeration,

$$
L(w)=\sum_j (CS)_{bj} L(w b j).
$$

[The original coefficients obey the same rule](FromContact.lean).
At full degree both are alternating, with the sign of the slot
permutation. Repeated slots vanish and at excessive degree a repeat
is forced. [Induction on the missing degree](Identification.lean)
now identifies the two functionals up to the reading of the fully
saturated word. This includes the case of zero constant term.
[Linearity and the contact calculation](EveryPolynomial.lean)
give the identities for every free polynomial.

## Orientation and normalization

Moving the top word through the mass operator contributes $r^{-2p}$.
The projected reading $h$ of the resulting saturated ket satisfies
$(1-m)h'(m)=-p h(m)$. [The solution](TopMass.lean)
$h(m)=(1-m)^p h(0)$ cancels this factor for all $m<1$.

At zero time the kernel is $I/2$. The original charge orientation
on an even box fixes the [initial top reading](Orientation.lean)
to $2^p$. The [derivative](ThermalTrace.lean) of the top reading
$Z$ is $\operatorname{Tr}(HR)Z$. In the spectral representation
[the positive solution](Partition.lean) is

$$
 Z_u=\exp\left(\tfrac12\sum_j\log(1+e^{2u\lambda_j})\right).
$$

[Scalar identity](ScalarIdentity.lean) and
[determinant](NormalDet.lean) fix both its size and sign.
[The corner calculation](Occupied.lean) realizes the abstract
identities on the comparison space.

## Which polynomial goes into the integral

For $m<1$ and real $u$, the two [exact readings](AllSources.lean)
are

$$
\begin{aligned}
\langle P(F_r)K_m\rangle &= Z_u\,{\rm Ber}_{CS}(P),\\
\langle P(rX)K_m\rangle &= Z_u\,{\rm Ber}_{CS}({\rm order}(P)).
\end{aligned}
$$

For an unscaled active insertion $P(X)$, replace $P$ in the second
line by $P(r^{-1}\cdot)$, scaling each generator inside the
polynomial first. For $m=0$ the first line uses precisely $F$.
[The massive packet lemma](MassPacket.lean) applies the second
line after the two halves of a strict reflected product separate.
[The positive matrix](MassGram.lean) uses the normalized tilted
integral with this rescaled packet for $0\le m<1$. The proof does
not extend the source rescaling through $m=1$.

The multiplier $Z_u$ is positive even if an inserted reading is
zero. Separately, for finite heat time and $0\le m\le1$, the
[soft vacuum is strictly positive](LocalSign.lean) by
[nonvanishing](Congruence.lean) and continuity to mass one. The proof
uses strict contraction of the finite sign approximation, the
spin reality relations and congruence to the oriented charge form.
[Integration](PositiveLinks.lean) retains strict positivity. This
last fact is used in differentiating normalized gauge integrals.
