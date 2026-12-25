# An equation acting on all observed slots at once

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Input main **c7c3ce578a88839e45e0537142eeb153c6d455c4**.
Output [this directory](./). Map 1.11.0,
[ledger](../../milestones/ledger.json) **054516dca5c686a4927b270c4a219d5bd61972e5**,
[assessment](../../milestones/assessment.json) **970a655d1c61d852817b7330bcefaf6e34ab3894**,
[full higher coefficients](../../milestones/physical_suppliers_1_8.md)
and [obstructions](../../milestones/obstructions.md).
All previous local proofs in this series refer to this input.

Use the gauge-dependent words of [original forms (2)](sources20_temporal_forms.md),
blob **b556461134bc79ebd40b319440b0d72159e09b34**,
at physical resolution. The first question is the missing
**mixed** contact between a bare equation in
[joint (1)–(2)](overlap_division_joint_dec24.md)
and an ordinary row at a fixed observing level of
[probe §1](overlap_spectrum_probe_dec25.md).
In [combined (4)](overlap_division_combined_dec25.md)
that contact is explicitly subtracted. The proof of
[witness (3)](overlap_spectrum_witness_dec25.md)
uses that prescription and only one observing level per product.

## 1. The unreduced contact

Use [November Proposition 118.6 and Lemma 118.7, pp. 954–955](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
for the order of substitution and shared sampling,
with the actual adjoint substitution in [chain (2)–(4)](overlap_occupied_chain_dec24.md),
blob **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
Keep the fitted thermal law at zero mass and all the
parameters of [the common limit §1](overlap_spectrum_limits_dec25.md).
Write $a=a_N$, $y=x_N$, $d=3^i$ for the physical period,
$t=\lfloor(\log_L\log y)/8\rfloor$ and use
$d\mu,\mathcal Z,B_t,v_t^{\rm hist}$ from
[variation §2](overlap_division_variation_dec24.md).
In particular $d\mu$ includes the original gauge density
and the normalized auxiliary kernels. Fix every link and
every draw here. Let $v_t^{\rm hist}$ be represented by
its polynomial $T=\Phi(v_t^{\rm hist};\zeta)$ in the
output slots $\zeta$. Use the orthonormal coefficient norm.
$\Phi$ is [words (1)–(2)](overlap_occupied_words_dec24.md).

Take an elementary equation row $F=a^{-1/2}v^T$ before
the original $D$ and put $e=F C^{-1} B_t^T$.
Moving the equation source to the left, its contact
with **these** slots gives
$$
                         (e\zeta)\,T.                              \tag{1}
$$
In fact (2) of [insertions](overlap_division_insertions_dec24.md)
has the mixed term $\xi F C^{-1}B_t^T\zeta$.
Removing the equation self-contact and the fine
contact between two output slots leaves exactly (1)
as the coefficient of $\xi$. The other sources are
set to zero in this calculation. It also follows
from [chain (4)](overlap_occupied_chain_dec24.md) that
right multiplication by $(F C^{-1})\eta$ on the
microscopic coefficient polynomial passes to right
multiplication by $e\zeta$. With the original even ket
the two sides of (1) have the same order sign.
For several multiplications use the displayed mixed
exponential in its original source order.

For any fixed $\delta>0$, on a bounded elementary
profile ball and at fixed $d$,
$$
                  \|e\|\le C_{\delta,d}a^{-\delta}.                 \tag{2}
$$
Indeed $\|B_t\|\le L^{-(N-t)/2}\exp(\sum_{j=t}^{N-1}|z_j|/2)$
by the Schur bound of variation §3, with $z_j$ the fitted
wave. By [trajectory §4](overlap_occupied_trajectory_dec24.md)
the sum is $o(N)$ uniformly in the upper cutoff. Also
$L^{t/2}\le(\log y)^{1/16}$. Each grid column before
$a^{-1/2}$ at a single width has bounded counting norm
by the isometry or the within-cell profile bound. A
sum over widths costs at most the square root of their
number times the square budget. The local columns cost
at most a fixed polynomial in $1+y$, and the rays have
bounded norm. All these losses fit (2).
The same estimate holds for a fixed finite combination.
It is too weak to pass (1) to the limit.

## 2. The missing line

Let $e$ now be any complex row on one output chirality
$\sigma$. Write $e'= \bar e J_{\rm spin}$ for its partner.
For an output polynomial $P$ let $\langle\xi_t,P\rangle$
mean the complete-line reading of variation (2) in
paired order. Here $\xi_t$ is a numerical vector, with
$\|\xi_t\|=2^{3V_t}$, distinct from the equation source.
We claim
$$
 \boxed{\displaystyle
 \|(e\zeta) T\|^2
    =\|T\|\,
       \langle\xi_t,\sigma(e\zeta)(e'\zeta)T\rangle,\qquad
       \langle\xi_t,\sigma(e\zeta)(e'\zeta)T\rangle\ge0 .}          \tag{3}
$$

For a unit row choose it and its partner as the first
line of a paired orthonormal output frame. This just
replaces the rows of $B_t$ by other paired rows, allowed
by [square §3](overlap_division_square_dec24.md).
The reading is unchanged. Indeed in each chirality it
is pairing against the exponential of the signed sum of
the two-slot basis products over all lines. The sum is
the bivector of the preserved skew matrix in that
chirality. All the operations use one common frame.

In variation (1) give the first line strength $s$,
all others strength one. Write $P_0,P_1$ for the
complete-line sums omitting and using this line.
Both are nonnegative. Write $A_k$ for the sum of
squares of the coefficients taking $k$ of its slots,
$0\le k\le 2$, with no restriction on the other slots.
Then
$$
      A_0+s A_1+s^2 A_2=(P_0+s P_1)^2,\qquad
                  \|T\|=P_0+P_1 .
$$
The two single slots contribute equally to $A_1$.
This follows by the simultaneous paired antiunitary
on input and output. In the Fock space it fixes both
paired volumes and sends the two $X$ letters on each
line to their partners up to sign, by words (1).
With $B_t$ intertwining the two antiunitaries,
it takes a coefficient into its conjugate on the
partner selection up to the reordering signs. The
remaining selections are summed without restriction.
The squared norm after exterior multiplication is
therefore
$$
            A_0+A_1/2=P_0(P_0+P_1).
$$
Completing the first line with the sign $\sigma$
reads precisely $P_0$, since these two signs cancel
and an already occupied slot kills the term. Scaling
and the zero row give (3) in general. This includes
a line forced by the kernel, for which $P_0=0$.

Thus for a random row of this chirality
$$
 \frac1{\mathcal Z}\int\|(e\zeta)T\|\,d\mu
 \le\left(\frac1{\mathcal Z}\int\|T\|\,d\mu\right)^{1/2}
     \left(\frac1{\mathcal Z}\int
       \langle\xi_t,\sigma(e\zeta)(e'\zeta)T\rangle\,d\mu\right)^{1/2}.
                                                                    \tag{4}
$$
The last integral is a linear evaluation of a
two-letter insertion. In particular (4) needs
neither an inverse nor a restriction to fields
of positive vacuum weight. At a general spin
row split into its two chiralities first.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
