# The signed scalar line and its response on the thermal torus

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap B08.5 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [action (1)–(4)](overlap_charged_action_dec25.md)
at **867618f33945ee8199a555b45a3c8e54fac96d79**.
All fits and all source weights are those of the
original trajectory. We keep the scalar coefficient
in units of the original half overlap and display
the conversion to the Ward units separately.

## 1. The scalar direction

Use [insertions §2](overlap_division_insertions_dec24.md),
blob **580320f6fd4bbbce6466c0472710532b7ed59b82**.
In its two charged coordinates take the signed
basis of action (2), including $h^{-2}$ on
each stencil. Thus the bare scalar insertion
per root is $h^2 U_N^o v$ for $v=(1,1)^T$.
The constant pair test $P_3$ in these coordinates
includes $h^2$. At zero momentum on a lift
the particle slots are the two plus creators
rotated by $J_{\rm spin}$ and the holes are
the two minus removals. By adjoint color
invariance, the coefficient of the color
pairing can be read on any one matching color.
Each same-type alternating spin space is
one-dimensional. The opposite-type constant
has no invariant vector by [lifts (1)](overlap_occupied_lifts_dec24.md).
In particular it is not another soft scalar.

The real structure $u\mapsto J_{\rm spin}\bar u$
on paired tensors acts by conjugation of these
two coefficients, since on one Weyl pair
$\det J=1$. For spatial reflection the spin
lift sends the two Weyl spaces to each other
by unitary two-by-two matrices $T$ with
$TJT^T=J$. Thus $\det T=1$, also for the
conjugate matrix. The extra $J$ on the plus
creator has determinant one. By
[rotation §1](overlap_occupied_rotation_dec24.md)
the two creation phases multiply to
$(-\mathrm i)^2=-1$ and the two removal
phases to $\mathrm i^2=-1$, with no
interchange of the ordered factors. Reflection
therefore exchanges the **signed** coordinates
and conjugates their entries. The scalar line
fixed by both symmetries is exactly $\mathbb R v$.
The difference of the two signed coordinates
is the other mass direction and is excluded
for this real perturbation.

Use the paired placements of
[transport §1](overlap_charged_transport_dec25.md),
blob **78d58c4e625f6eebd70bb0d34e15bec3a3627bf3**.
They preserve the reality of lifts §1. Equivalently
group the conjugate contour pieces on identical
supports before the reflection average. Both
symmetries thus intertwine the maps in
[inverse (1)](overlap_division_inverse_dec24.md),
including the signed reading. Consequently
$M_s$ on this block is real with identical
diagonals and identical off-diagonals. Since
$H_\tau=1$ here and $\|L^3M_s-1\|\le1/4$
by inverse §1, both eigenvalues are positive.
Use the **existing** inverse product $C_{t,s}$
of inverse §3, restricted to this block, and
write $c_{t,s}$ for its eigenvalue on $v$.
By transport (4),
$$
 0<c_{t,s},\qquad
  e^{-C_{B,L,h}x_s^{-B}}\|C_{t,s}\|
         \le c_{t,s}\le\|C_{t,s}\| \qquad (B>0).                    \tag{1}
$$
Indeed apply the smallest singular value bound
to $v$. No assumption of equality of the two
eigenvalues is needed.

## 2. Differentiating the microscopic mass

Keep the actual uniform perturbation (2) of
action on the left of the microscopic ket.
There is no scalar extraction at first order,
by charge. At level $s$ its derivative, per
parent root $o$, in the integrated arrays is
$$
 \boxed{\displaystyle
     \frac{h^2 L^{4(N-s)}}{c_{N,s}} U_s^o v .}                       \tag{2}
$$
At $N$ this was just checked. For the induction
step the sum over the $L^4$ child roots introduces
$L^4 B_s^o=L^4 U_s^o M_s$ by inverse (1).
Use $M_s v=c_{s+1,s}^{-1} v$ and
$c_{N,s}=c_{N,s+1}c_{s+1,s}$. The perturbation
is periodic because the two thermal signs
multiply to one. Equation (2) transports the
whole derivative, including the exceptional
increments. There is no restriction on the
other unmarked fermion degrees in this argument.

On short regular lifts take $P_3$ and divide
by $h^2$ to read coefficients in the ordered
basis without letter weights. By $P_3U_s^o=1$
the derivative of either signed component
is $L^{4(N-s)}/c_{N,s}$. The derivative of
the coefficient per unit length is therefore
$L^{4(N-s)}/(a_s c_{N,s})$. To express a change
of one unit in this latter reading at $s=0$
the corresponding bare tangent is exactly
$$
 b_N=a_0 L^{-4N}c_{N,0}=a_N^4 a_0^{-3}c_{N,0},
 \qquad
 \frac{b_N}{q_N}=h^2 a_0^{-3}
                    \frac{c_{N,0}}{\|C_{N,0}\|},\qquad
 q_N=\frac{a_N^4}{h^2}\|C_{N,0}\| .                                \tag{3}
$$
Here $b_N$ is the bare mass tangent, distinct
from the cover radius $b(x_N)$. It has units
of length and is positive. The second equality
compares to [measures (1)](overlap_charged_measures_dec25.md)
with its exact weights. For each $\varepsilon>0$
[powers (3)](overlap_charged_powers_dec25.md)
gives
$$
 A_\varepsilon^{-1} a_0 L^{-(1+\varepsilon)N}
 \le b_N\le A_\varepsilon a_0 L^{-(1-\varepsilon)N}.
$$
At $m=b_N u$, where $u$ has inverse length units,
(2) times $b_N$ simplifies to
$h^2 a_0 L^{-4s}c_{s,0} U_s^o v$.
Thus the bound of inverse (7) applies verbatim.
This only parametrizes the original mass
perturbation. It makes no change of measure
or renormalization of the measured current.

## 3. An actual pair of thermal modes

The zero argument of the short Taylor reading
does not belong to the thermal mesh. We verify
the response directly on the full intrinsic
quadratic of action (4). At flat links take
the two allowed modes $p=\pi e_0/n_0$ and
$-p$ of [wave §1](overlap_occupied_wave_dec24.md),
blob **98e52052436fd601bd05b5449c38bdfced0c89c0**.
Use the ordered plus or minus spin pair
just specified. On its two legs insert the
respective projected tests at $p,-p$ and
also at $-p,p$, averaging the two values.
Concretely use the exterior coefficient on
plane waves of norm one, with the two fixed
spin tests dual to the rotated plus or
ordinary minus coordinates, and the same color.
Take the minus sign on the hole pair. In the
hole space the projection is conjugated. The
alternating two-slot coefficient uses determinant
evaluation, so a term $X_1 X_2$ at a single
root has unit test on the ordered constant
coordinate pair before the spatial volume
factor. The two normalized plane waves give
a factor $n_s(i)^{-4}$, canceled by summation
over the translates. Interchanging the momenta
in the average makes the spin coefficient
alternating. The two reality symmetries of
§1 apply to this average, since a spatial
reflection preserves the time direction.
The two signed readings therefore coincide
and are real for the real uniform mass.

Denote the common dimensionless reading by
$\mu_s(m)$. This is a reading of the **full**
logarithm, with no short-support convention.
For the bare level use the mass ket of action
(1) directly. Then
$$
 \mu_s(0)=0,\qquad
 \left|\,\frac{c_{N,s}}{L^{4(N-s)}}\,\mu_s'(0)-1\right|
       \le C\left(\pi/n_0+e^{-A m_L}\right),\qquad
                  m_L=\lceil L^{1/3}\rceil .                        \tag{4}
$$
Here take a fixed output exponent $A>2$
of inverse §1, with a spare exponent if
necessary. For the proof use (2) in the
regular exponent, since at the test links
the packing is empty and the displacement
does not vary. On a short patch lift both
legs relative to the marked root. The spin
sign belongs to that lift. The difference
of the product of their phases from one
has absolute value at most $8 |p|d_o(I)$.
Both projection variations cost $C|p|$ by
[bands (4)–(5)](overlap_occupied_bands_dec24.md).
The two-leg moment and the $h^2$ cost are
included in inverse (2). The constant reading
on this part is precisely $P_3 U_s^o v=v$.
On the rest of the regular terms take the
absolute value on the **actual** mesh. Each
has cover at least $m_L$, so the error is
at most $C e^{-A m_L}$. At $s=N$ the
two open legs are the projections of the
raw $X$ slots on the undressed state.
The same estimate follows from the projector
variation alone. This proves (4), uniformly
in $s,N,i$. With $L$ then $n_0$ chosen as
in wave §1, make the right hand side at
most $1/4$. In particular
$$
 \frac34\le \frac{b_N}{a_0}\mu_0'(0)\le\frac54 .
$$
The argument uses only a fixed finite set of
output exponents and the same order of choices
as the kinetic fit.
## 4. A local test of what this coefficient measures

At the held output links, apply the original
centered mass operation
$e^{-X^T C m X/2}$ **at this scale** to the
complete interacting ket at zero mass, with
the corresponding external source rule of
action (3). This is a test of the local tensor,
distinct from propagation of the microscopic
parameter in (2). Its leading response can
be computed without assuming that the ket
is Gaussian.

Write $W$ for (4) of action at these links.
In the excitation representation each $X_i$
is exterior multiplication by its open part
$\ell_i$ plus contraction $\iota_i$ by its
other part. This follows by commuting $X_i$
to the right through the open letters. For
a plus creation the open projection is $1-H$
and the contraction is on the holes, for a
minus removal the open projection is the
conjugate occupied projection and the contraction
is on particles. Include $J_{\rm spin}$ on
the plus column. If $W_j$ denotes its degree
$j$ term, differentiation of the logarithm
in a single ordered pair of (2) of action
gives the two-excitation tensor
$$
  \left[e^{-W}(\ell_1+\iota_1)(\ell_2+\iota_2)e^W\right]_2
    =(\ell_1+\iota_1 W_2)(\ell_2+\iota_2 W_2)
                           +\iota_1\iota_2 W_4 .                    \tag{5}
$$
Here the operators act on the exponential as
a polynomial. Indeed conjugating one operator
adds multiplication by $\iota_j W$. The
degree-zero part is removed by differentiation
of the line. Higher degrees cannot enter (5)
directly since at most two contractions occur.
They have already entered the determination
of $W_2,W_4$ through the full integration.
In particular simply projecting the two open
legs would miss the last term.

At flat links use the same pair of physical
modes as in §3. The first product of open
legs, summed with the signs of (2) of action,
gives one in each signed coordinate at zero
on the lift, with error at most $C|p|$ at
the stated modes. All other terms in the
summed reading of (5) have total modulus
at most
$$
     C_L(\|E_s\|+\|E_s\|^2).
$$
Here $E_s$ is the unmarked regular array.
To see this, the displacement at identity
vanishes, and for degrees two and four the
sum of absolute coefficients of the projected
array with one fixed slot is bounded by
$C_L\|E_s\|$. Average the fixed spatial site
over its translates before taking the anchor
sum, as in wave §1. The fixed number of
choices of the distinguished slot and spin
and color contractions cost a constant. Each
projector costs its endpoint sum. For each
insertion site, summing the remaining
coefficients of $\iota_j W_2$ or
$\iota_1\iota_2 W_4$ therefore costs at most
$C_L\|E_s\|$, using a supremum on the second
contracted row if needed. For the product use
the two separate bounds at that same site.
The plane wave volume factor cancels the
site sum. Reset (1) makes the error uniformly
small after delay. At the bare flat chart
the positive-degree correction is zero.
Thus the full local mass insertion also has
a nonzero component, within $1/4$ of one
after the stated choices, on the same unique
real scalar coordinate.

Finally with the smooth auxiliary width
$M\theta_M=1$ the reference operator associated
to the occupied ket is $D_H=P_+H+P_-(1-H)$
by words (2). At flat links on the lift
$$
 D_H(0)=0,\qquad \partial_\mu D_H(0)
     =\Gamma\partial_\mu P_M(0)=\mathrm i\gamma_\mu/2,\qquad
 \partial_m(m+(1-m)D_H)(0)\big|_{m=0}=1 .
$$
This fixes the half-overlap units used throughout.
The fitted interacting kinetic reading has the
same reference and exactly zero correction
in wave (1). The dimensional coefficient of
the signed local tensor is $\mu_s/a_s$.
With the factor two of the original Ward
identity the corresponding mass comparison
uses $2\mu_s/a_s$. The measured mass itself
is always the **original** $\mathfrak m/a_N$,
including its defect, not a substitution of
$2m/a_N$. Neither (4) nor (5) sets the
finite interacting conversion factor between
the two readings equal to one.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
