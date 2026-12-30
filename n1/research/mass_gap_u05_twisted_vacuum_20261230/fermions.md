# The fermionic comparison

This proof uses finite CAR representations and an operator exponential.
It supplies the inequality in [Vacuum energy (5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L228-L256)
without introducing an infinite space of cut strings.
All times $u$ and coefficients $m$ in this note belong to the
auxiliary matrix element. Assume $u\ge0$ and $m\in\mathbb R$.

## The filled and empty states

Write $c_j=a_j^\dagger$ and $d_j=a_j$ at a fixed site and color.
Spin indices in this section run from 1 to 4. The occupied column
$\Omega_+$ fills 1 and 2. For each site and color the signed hole pair
is $-d_1d_2$. Its adjoint $c_1c_2$ refills the modes with coefficient
$+1$. Acting with the product of all the hole pairs on $\Omega_+$
specifies the phase of the empty vector.
[EmptyState](EmptyState.lean) proves its norm is one and all removals
annihilate it. The argument uses only the CAR and distinctness of the
pairs, so a different order of these pairs also works.

The two operators, summed over sites and colors, are
$$
 Y=\sum(c_3c_4-d_1d_2),\qquad
 B=\sum(c_1c_2-d_3d_4)=Y^\dagger.
$$
For a single positive chirality pair, $v=-d_1d_2$ and $w=c_1c_2$
square to zero. Thus $e^w v\,\Omega_+=(1+v)\Omega_+=e^v\Omega_+$.
Different pairs commute. [`Oriented.list`](EmptyProduct.lean) proves
the product identity against an arbitrary matrix on the left.
Adding the negative chirality pair gives [`oriented_initial`](Unpacking.lean).
Equivalently, for $J=$ `spinJ` and $C=-J\Gamma$ in the
[actual Weyl basis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L75-L99),
$$
 e^Y\Omega_+=\exp\left(\tfrac12 c^T J c\right)|\emptyset\rangle,\qquad
 B=-\tfrac12 X^T C X,\quad X=(c_2,-c_1,d_3,d_4)^T .
$$
[Bilinear](Bilinear.lean) contracts both matrices explicitly. This is
the field order of [Words (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_occupied_words_dec24.md#L55-L61)
and [Charged action (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_charged_action_dec25.md#L34-L46).

In Lean the exterior evolution is defined by its finite Fock
generator $Q(H)=\sum_{ij}H_{ij}c_i d_j$. In the notation
$\Gamma_{\rm ext}(e^{uH})$ of [Plane (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md#L19-L58)
this is $e^{uQ(H)}$. On degree $k$, $c_i d_j$ replaces each
occurrence of $e_j$ by $e_i$ with the exterior signs. Differentiating
$\bigwedge^k e^{tH}$ on a simple wedge therefore gives the same
constant-coefficient matrix ODE with identity initial value.
This last explanation of the notation is on paper. The Lean proof
works directly with the generator, including all occupation degrees.

The microscopic reading is
$$
 Z(H)=\langle\Omega_+,e^{mB} e^{uQ(H)}e^Y\Omega_+\rangle .
$$
As a separate normalization check, [ZeroTime](ZeroTime.lean)
proves $Z(H)=(1+m)^{6n^4}$ at $u=0$. Each of the two independent
channels per color contributes $1+m$ by [PairFactor](PairFactor.lean).
The vanishing case $m=-1$ is included.

## Spin and color

Use the lower coordinates and reflection of [the gauge argument](gluing.md).
For normal $a$ put $R=-\gamma_a\Gamma$ and
$P_\pm=(1\pm\gamma_a)/2$ in this section only.
$P_\pm$ here are normal hopping projectors. The filled state above
uses **chirality**. The two choices must be kept distinct.

The signs here follow the Wilson convention with the thermal minus
on the link from $n-1$ to $0$. The middle contribution
to the upper-row lower-column block is the backward hop
$-\Gamma P_+=-R P_+$. The last contribution is forward with
thermal minus and is $+\Gamma P_-=-R P_-$ before the seam change.
Thus rotating the upper columns by $R$ makes both cut blocks
negative Gram matrices. On the exit the sign on color $c$ changes
from $+1$ to $-\operatorname{Ad}(\Omega_a)_{cc}$ when that axis is
added. The three entries of $\operatorname{Ad}(\Omega_a)$ are
$(1,-1,-1)$, $(-1,1,-1)$, or all ones, respectively for the first
axis, second axis, or either remaining axis. See [Color](Color.lean),
[Channel](Channel.lean) and [Seam](Seam.lean).

The frame rotation is a permutation with entries of absolute value
one, some imaginary. [Monomial](Monomial.lean) handles each spin
frame by literal matrix identities. On the two halves
[`packed_Wilson`](PairedBlock.lean) proves
$$
 H_{\rm adapted}=
 \begin{pmatrix}
    H_x & -\sum_j s_j v_j v_j^\dagger\\
    -\sum_j s_j v_j v_j^\dagger & -H_y
 \end{pmatrix}.
$$
$H_x,H_y$ are the restrictions from the two independent gauge fields
with axis $a$ erased. The other three axes retain their seam choices.
They are Hermitian and have trace zero by [SelfAdjoint](SelfAdjoint.lean)
and [Compress](Compress.lean).
The $v_j$ are the columns of the appropriate hopping projector on each
cut, with zeros at the other sites. The signs $s_j$ above act on
these column labels. Each block is proved before taking a trace or
forming an integral.

## A second representation of the CAR

Let $K$ be occupation parity on the half Fock space. Represent the two
halves on matrices $M$ over that space. Write $a_p$ for creation
when $p=1$ and removal otherwise. The two actions are
$$
 M\longmapsto -iK a_p M,\qquad
 M\longmapsto \begin{cases}
       -i K M a_p & p=1,\\
       +i K M a_p & p=0 .
    \end{cases}
$$
The vacuum functional reads the filled diagonal entry of the operator
applied to the filled rank-one projector. [Relations](Relations.lean)
and [BothSides](BothSides.lean) verify the CAR and the two annihilation
laws. The occupancy on the second side is complemented, exactly as the
spin permutation requires.

[Filled](Filled.lean) compares arbitrary words by moving a letter
through the other letters and using the two vacuum laws. The
comparison allows an arbitrary common left context. It passes from
polynomials to exponentials in operator norm by [Extension](Extension.lean)
and then to the entire complex reading by [`value_eq`](Reading.lean).
This proves that changing representation separately for each normal
leaves the **same** microscopic observable. The local gauge change
also preserves occupancy. Orthogonality of the color frame preserves
the onsite pair sums. [ComplexGauge](ComplexGauge.lean) proves
invariance and continuity before restricting to admissible fields.

## Evolution and reality

The two boundary exponentials act by left and adjoint right
multiplication, proved in [Pairing](Pairing.lean) and
[Endcaps](Endcaps.lean). The interior generator on $M$ becomes
$$
 {\cal L}_{xy} M=A_x M+M A_y^\dagger+
       \sum_j s_j D_j M D_j^\dagger .
$$
Here $A_x=u Q(H_x)$ on the half space. Each $v_j$ gives two
terms $D_j$, the creation operator linear in $v_j$ and removal
antilinear in $v_j$, both multiplied by $\sqrt u$ and carrying the
same sign. Reordering the holes would also give a scalar proportional
to $\mathrm{tr}(H_y)$. Its exact vanishing is used in
[Drift](Drift.lean) and [Scattering](Scattering.lean). The resulting
identity for the complex integrand is [`pasted_value`](Pasting.lean).

For the unsigned generator, put $t=1/k$ and take $k$ iterations of
$$
 M\longmapsto(1+tA_x)M(1+tA_y)^\dagger+
      t\sum_j D_j(x) M D_j(y)^\dagger .
$$
The order $t^2$ term ensures this step preserves sums of squares.
Its limit is $e^{\mathcal L}$ by a telescoping estimate comparing
the powers with the powers of $e^{t\mathcal L}$. The proof compares
the first derivatives at zero and bounds intermediate powers.
No commutation of the drift with the other terms is used.
See [Powers](Powers.lean), [Generator](Generator.lean),
[Dynamics](Dynamics.lean) and [Flow](Flow.lean).

Use two copies of every argument, multiplying $D_j$ on the second
copy by $s_j$. Matching copies give the unsigned kernel since
$s_j^2=1$. Different copies give the signed kernel.
[`signed_tested`](SignedFlow.lean) proves joint positivity of their
real readings. Combining it with the cut kernel and removing the
axes gives [`thermal_bound`](Thermal.lean).

Finally exchanging $x,y$ conjugates the complex reading by
[Adjoint](Adjoint.lean) and [ComplexFlow](ComplexFlow.lean).
The cut density is symmetric even with the seam. The imaginary part
integrates to zero by [`imaginary_zero`](Cancellation.lean). This
gives the bound on the complex modulus in [Full](Full.lean) and
[Plane](Plane.lean), with no pointwise reality requirement.
