# The signed transfer determinant for a rectangular substitution

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C17, C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [chain (1)–(7)](overlap_occupied_chain_dec24.md)
through **c757f0f7664609441efde2782d3deb0ffa2ae885**.
The [November transfer](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(118.13)–(118.14), Lemma 119.2 and (119.18)–(119.21)
use a square stencil and its inverse. We derive the transition
directly on the retained columns. The determinant includes the
normalization of the discarded modes.

## 1. The augmented exterior product

Use fine and coarse one-particle spaces $F,G$. For signs
$+,-$ a subscript denotes projection onto that chirality.
Give every quaternionic space its paired volume element from
[occupied words §1](overlap_occupied_words_dec24.md), using
plus before minus on a chiral space. For a top wedge $v$ let
$[v]$ be its coefficient in that volume element.

Let $S:F\to G$ be real and spin blind, including winding
signs, with no rank condition. Write $\mathcal C_S$ for
chain (2) with this substitution. Introduce the maps into
$F_+\oplus G_-$
$$
             A_F u=(u_+,S u_-),\qquad
             A_G z=(S^\dagger z_+,z_-).                             \tag{1}
$$
Use $\bigwedge A_F$ for the action on all exterior powers.
For a fine wedge $v$ of degree $r$ the output has degree
$r'=r-\dim_{\mathbb C} F_++\dim_{\mathbb C} G_+$, and is zero
for an impossible degree. For all coarse test wedges $w$
of complementary degree,
$$
 \boxed{\displaystyle
 [(\mathcal C_S v)\wedge w]
  =[(\bigwedge A_F)v\wedge(\bigwedge A_G)w].}                          \tag{2}
$$
The brackets use $G$ on the left, $F_+\oplus G_-$ on
the right. In particular this is an identity on arbitrary
individual-slot coefficients.

To prove it first define the map by the right side, using
nondegeneracy of the exterior pairing and the stated zero rule.
Testing by the entire $G_-$ gives the unchanged filled-plus
bra, by triangularity. A coarse plus creation passes to a
fine creation at $S^\dagger z_+$ since their images under
(1) agree. Passing the extra vector across both wedges costs
$(-1)^{r+r'}=1$. For a coarse minus removal contract the
product on the right with $(0,z_-)$, now taking the test
one degree larger. The product before contraction vanishes
in degree one above the top. The two terms contract the fine
wedge at $S^\dagger z_-$ and the test at $z_-$ respectively,
with the latter sign $(-1)^r$. The identical calculation on
the left has sign $(-1)^{r'}$. This proves the removal
identity. The same exterior products prove the statements
at the two degree boundaries. Thus the bra on all the words
of chain (4) is prescribed, proving uniqueness by unitarity
of $\Phi$. Conversely these rules recover the donor substitution
whenever its upper and lower columns are both $S^\dagger$.
The proof works also with separate upper and lower columns
by using their respective maps in (1).

## 2. A single positive scalar and the displaced wedge

Let $P,H$ now be the fine and coarse occupied projections
as in the two-space comparison in donor §119. Neither is
the fixed plus projection in general. Both respect the
quaternionic structures. Write $\Psi_P,\Psi_H$ for their
paired wedges. Allow a displacement $C_{\rm gr}=(1-P)G_s P$
using the one-particle coefficient of donor (118.8).
Here $C_{\rm gr}$ is the graph matrix, distinct from the
Majorana charge $C$. Put $B=1+C_{\rm gr}$. The input
is $v=(\bigwedge B)\Psi_P$ with **no** length adjustment.
Define the compressed matrix
$$
 A:\operatorname{ran}P\oplus\ker H\ \longrightarrow\ F_+\oplus G_-,
 \qquad A(u,w)=A_F B u+A_G w.                                       \tag{3}
$$
Use the paired orientations of both summands in order.
The occupied output coefficient is
$$
 \lambda=\langle\Psi_H,\mathcal C_S v\rangle
 =\begin{cases}
       \det_{\mathbb C} A & \dim_{\mathbb C}\operatorname{ran}P
       -\dim_{\mathbb C}F_+=\dim_{\mathbb C}\operatorname{ran}H
       -\dim_{\mathbb C}G_+,\\
       0 & \text{otherwise}.
   \end{cases}                                                      \tag{4}
$$
Indeed choose $w=\Psi_{1-H}$ in (2). For a quaternionic $B$,
(4) is nonnegative at every field. The nonzero singular
values in a quaternionic singular value decomposition occur
in pairs, and both unitary changes preserve the paired volume.
This proves the claim also for a nonunitary graph. On an
invertible compression the real logarithm is
$\tfrac12\operatorname{Tr}\log(AA^\dagger)$, with the
trace on $F_+\oplus G_-$. It needs no logarithm of a
gauge-dependent phase. For a complex perturbation $\delta A$
with $\|A^{-1}\delta A\|<1$, add
$\operatorname{Tr}\log(1+A^{-1}\delta A)$ by its series,
with the unperturbed inverse and no conjugation of the
perturbation.

Suppose $A$ is invertible. Split its inverse into the two
component rows $K,T$ with ranges $\operatorname{ran}P,\ker H$.
Use the output graph $Y=-T A_G H$. Then
$$
 \boxed{\displaystyle
 \mathcal C_S v=\lambda\,\bigwedge(1+Y)\Psi_H .}                      \tag{5}
$$
Indeed $T A_G=1-H-Y$. In (2) eliminate the first block
of the test columns by the input columns, leaving
$\lambda$ times the determinant of $T A_G$ on the test
columns into $\ker H$. Eliminating the occupied block
against $(1+Y)\operatorname{ran}H$ in the coarse space
gives the identical determinant. This proves (5) at every
exterior coordinate, including the orientation.
At a singular compression retain (2) itself. Vanishing of (4)
does not imply vanishing of (2).

## 3. Arbitrary fine letters

For a creation $a^\dagger(x)$ use the linear vector $x$,
for a removal $a(y)$ the usual antilinear argument $y$.
Set
$$
       M=B K A_F,\qquad E_h=B K A_G H,\qquad
       E_p^\dagger=T A_F.                                          \tag{6}
$$
The subscripts $h,p$ here designate hole and particle ends.
The matrix $M$ is a projection, generally oblique, onto
$B\operatorname{ran}P$, since $K A_F B|_{\operatorname{ran}P}=1$.
The exact transfer of any ordered fine word on $v$ is the sum
over disjoint pairs with the following weights, acting on (5)
in the remaining order:
$$
 \begin{array}{c|c}
 \text{pair in original order}&\text{contraction}\\ \hline
 a^\dagger(x),\,a(y)&y^\dagger M x\\
 a(y),\,a^\dagger(x)&y^\dagger(1-M)x\\
 \text{two of the same type}&0\\ \hline
 \text{unpaired letter}&\text{output letter}\\ \hline
 a^\dagger(x)&a_c^\dagger(E_p^\dagger x)\\
 a(y)&a_c(E_h^\dagger y)
 \end{array}                                                       \tag{7}
$$
The pairing sign moves paired letters together retaining
their order and leaves the unpaired letters in their order.

To prove it split creations into the arguments $Mx,(1-M)x$
and removals into $(1-M^\dagger)y,M^\dagger y$. The first
part of each kills the input wedge, and the second parts
anticommute among themselves. Moving each killing part to
the right gives exactly the first two lines of (7).
For a surviving creation,
$A_F(1-M)x=A_G T A_F x$ by (3). Thus (2) passes it to
the indicated coarse creation on **any** ket.
For a surviving removal, contract the augmented product as
in §1, now at $K^\dagger B^\dagger y$. Its fine argument
is $M^\dagger y$ and its coarse argument is $E_h^\dagger y$
since $K A_G(1-H)=0$. This proves (7) without using a
fine physical inverse. The two kinds of open letters are in
complementary coarse spaces and have zero mutual
anticommutators. The output (5) retains its full scalar
even for words whose vacuum projection vanishes.

Varying the displaced input by $B\mapsto(1+zD')B$
with an arbitrary matrix $D'$ gives, at $z=0$,
$$
        \partial_z \log\lambda=\operatorname{Tr}(M D'),\qquad
        \partial_z Y=E_p^\dagger D' E_h.                            \tag{8}
$$
These follow from the determinant derivative and
$\partial_z A^{-1}=-A^{-1}(\partial_z A)A^{-1}$.
Thus the graph derivative, internal covariance and scalar
are computed from one and the same compressed inverse.

With the physical $S$ in chain (2) or (7) all identities apply
including sources, before any integration over a gauge fiber.
With an auxiliary $S$ the bra remains fixed, so insertion of
the map **after** the measured word leaves that reading unchanged.
Replacing the measured $Q$ by a different $S$ inside a word
would require a separate identity.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
