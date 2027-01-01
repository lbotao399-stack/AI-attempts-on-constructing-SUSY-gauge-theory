# Calibrating the cubic primitive by a physical current column

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Input tree 747e247c45d690b88a3ad44f001cd91c44c95351. Independent review pending.

There are two normalization problems for the square. One is to pick
a primitive in the physical fields with the prescribed cubic symbol,
including the factor multiplying it. Another is to evaluate the scalar
which survives after subtracting its variation. We give an answer to
the first in a separated lattice prescription and a formula for the
second. The latter still needs an absolute chiral amplitude. Throughout
we assume the selected zero-energy massless AP construction and the
analytic inputs of [First §§1–3](../overlap_adjoint_20261205/reduced_differential_20261228/First.md),
including its [thin expansion](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
and charge identities. The [corrected-input qualifications](magnetic-comparison.md)
apply. We take the two regulator limits in that order at **fixed**
interior level before sending that level to infinity.

## 1. Independent determinations of a source and a product

Use the reflected convention of First. The symbol $S=C_0$ uses the
[complete partner file](https://github.com/lbotao399-stack/Quantum-BPS-Ring/tree/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift)
and $x=x_2$ uses [the cubic in §10](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/10-instanton-measure.md).
In the basis $T_a=-i\sigma_a/2$,
$S=2\operatorname{tr}(c_{10}c_{01})=-c_{10}\cdot c_{01}$.
Use the supplied identity $\delta x=S^2$ with the derivative jets of
First. We do not calculate the perturbative charge. The physical
field $\varphi$ is a fixed nonzero calibrated bilinear of this chirality.
A change of its units by a factor $b$ changes the answer for the
square by $b^2$.

Take the actual contraction $(i_l,\pi_l,h_l)$ of First §2 at interior
level $l$. Write $M=a_l^{-1}$, $u_l$ for the phase in
$d_l=u_l M^{-1/2}I_l^{-1}qI_l$, and $T_l=\pi_l d_l i_l$.
These act on **centered** fields. Use the same nested complements on
all the spaces. Define $f_l,\tau_l$ by
\[
 I_l^{-1}\varphi=f_l i_l S,\qquad
                 T_l x=\tau_l S^2 .                                  \tag{1}
\]
The first is an ordinary field comparison. The second is a current
insertion. For instance evaluate the charge by a shell around the
source and invert the ordinary field matrix as in
[reconstruction §1](reduction.md). No normalization by a two-chiral-field
vacuum number is required. We claim
\[
  c M^{-1-2\epsilon}\le |f_l|\le C M^{-1+2\epsilon},\qquad
  \tau_l/(-\zeta_l)\longrightarrow1,\qquad
  M^{4\epsilon}|\tau_l|\longrightarrow\infty,\qquad\epsilon=1/100,      \tag{2}
\]
where $\zeta_l$ is the independent spin-$3/2$ column of First (3).

Indeed the dimension-three scalar chiral line is the one in
[Curl §5](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md),
with the chiralities interchanged. For clarity, rotation scalar here
means the full scalar chosen for $\varphi$. At $n=0$, opposite spin
zero and charge two one must also allow the reflected bilinear at
dimension three. Only the chiral line is closed. This follows already
from the free nonzero image of the other bilinear, convergence of
$d_l$, and the existence of $\varphi$. The free cancellation gives a
nonzero closed $i_l S$, since at $N=2$ there is no output with three
ghosts. The bounds for $f_l$ follow from [Ring (5)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md)
and the absence of lower centered fields. For the second column the
only allowed output on the centered jet complex is $(4,4)$, a
four-ghost scalar with one derivative index on each letter. This
line is spanned by $S^2$ (the invariant alternating contraction of
two copies of each of the two color vectors). The putative lower
output $(0,0)$ is absent by centering. Now apply First (3) to the
fixed input $x$. In particular **the current column cannot be zero**
at sufficiently large interior levels. This also fixes its relative
sign without a phase choice for the spinning detectors.

For the product take disjoint smooth unit profiles as in First §3,
with vanishing positive moments to a fixed order above eight. At
$z$ use $M^4\chi_i(M(\cdot-z))$ for each profile and the physical
input $\varphi$ on each. Integrate against a fixed smooth center test
$g$. Average over simultaneous rotations to opposite spin zero and
weight zero, keeping charge zero. Call the resulting separated pair
$P_l(g)$. The average may be performed on the profile family. Equivalently
average the local expansion and rotate its error tests. The estimates
are uniform on the compact group. In the unreflected convention this
is the scalar and weight projection of Ring §6.

For an exterior word $W$ set $\operatorname{cov}_W A=\omega(AW)-
\omega(A)\omega(W)$. Put $b_l=M^4 f_l^2$. There are bounded vectors
$v_l$ in normalized coordinates with the assigned output through six,
such that
\[
 \begin{split}
 \operatorname{cov}_W P_l(g)
   &= b_l\,\omega\big(\overline O(I_lv_l;g)W\big)
                   +O_{g,W}(|b_l| M^{-3+3\epsilon}),\\
 v_l&\longrightarrow S^2,\qquad
                 \|d_l v_l\|\le C M^{-1+5\epsilon}.                  \tag{3}
 \end{split}
\]
Here the limit uses the fixed free representatives of the contraction,
with $S^2$ taken as the representative itself. To see the factor
$b_l$, each profile in First is unnormalized and the center integral
already carries $M^4$. Multiply by $(M^4f_l)^2/M^4$. The remaining
error is First §3 at output six. At the free limit no two of the
same-chirality gauginos contract, and the four letters exhaust the
assigned dimension. Thus only the constant Taylor term contributes.
The last bound is the chain error First (6) on two exactly closed
inputs. The projection in this argument commutes with the differential
when the output weight is shifted by $-1/2$. It need not be a full
right-spin projection.

One can fix $v_l$ by ordinary connected readings, using a square
minor separating the physical output space. Inverting in fixed
physical coordinates and then applying $I_l^{-1}$ changes $v_l$
by $O(M^{-1+5\epsilon})$ by Ring (5). This leaves (3) valid. The
approximating matrix can be fixed by taking the same nonsingular minor
as in the limit. A connected reading can use a centered exterior or
an independent vacuum copy. The latter is a subtraction, with its own
sector label as in [signed extraction](signed-charge.md).

## 2. A normalized field with a prescribed leading symbol

Project **first in fixed physical coordinates**. Let $K$ be any
fixed projection onto $\ker q$ in the centered physical output
sector through six. Use
\[
           v_l'=I_l^{-1} K I_l v_l,\qquad \pi_l v_l'=p_l S^2.
\]
The same output count as in (1) applies. We have
\[
 |(1-K)I_l v_l|\le C M^{-3+3\epsilon},\qquad
  |v_l'-v_l|\le C M^{-1+5\epsilon},\qquad p_l\longrightarrow1.          \tag{4}
\]
Indeed insert the varied exterior $qW$ in the first line of (3).
By the separated Ward identity both the product reading and its
vacuum subtraction vanish there, since the inputs are closed. Move
the charge on the remaining term back to the local field and use
a fixed finite family detecting $q I_l v_l$ through $13/2$. Invert
$q$ on the fixed complement to its kernel. Only now use Ring (5)
for $I_l^{-1}$. This proves (4). A small normalized error acted on
by $I_l$ directly could have components of low dimension and a
larger error in the physical fields.

Set
\[
 x_l^{\rm phys}
  = b_l u_l M^{-1/2} I_l
       \left(\frac{p_l}{\tau_l}\,i_l x+h_l v_l'\right).                  \tag{5}
\]
This uses the current column in (1), the centered product readings
of (3) and the ordinary and charge matrices in the finite spaces.
The field has dimension at most $11/2$, opposite spin zero, weight
$1/2$ and charge one modulo four. The term $h_l v_l'$ belongs to
the eliminated pairs. In particular
\[
 \frac{\tau_l M^{1/2}}{p_l b_l u_l}\,I_l^{-1}x_l^{\rm phys}\to x,\qquad
 \pi_l I_l^{-1} x_l^{\rm phys}
       =\frac{p_l b_l u_l}{M^{1/2}\tau_l}\,x .
\]
This fixes the cubic coefficient before adjoining the vacuum, even
though the inverse running factor diverges. In any calculation
retaining only the reduced coordinates the second formula is exact
at that level.

**Common subtraction.** For every fixed separated word $W$,
\[
 \boxed{\quad
 \omega\left((P_l(g)-\overline O(qx_l^{\rm phys};g))W\right)
   =\xi\left(\int g\right)\omega(W)+O_{g,W}(M^{-1+7\epsilon}) .\quad}     \tag{6}
\]
Here $\xi=\omega(\varphi(y)\varphi(0))$ for $y\ne0$ on the selected
functional. In particular (6) compares fields including their action
on nonvacuum tests. It makes no independent assignment of the scalar
part of a centered composite.

Indeed $d_l h_l+h_l d_l=1-i_l\pi_l$, $d_l v_l'=0$ and (1) give
\[
                 qx_l^{\rm phys}= b_l I_l v_l'.
\]
The error in (3) plus that in (4) costs $O(|b_l|M^{-3+3\epsilon})$.
Use (2) and the constancy of the separated chiral pair. This proves
(6) without requiring uniform convergence of a family of tests with
a shrinking separation on the regulated theory.

## 3. Scalar convention and the microscopic sector

For a common square $B_l=b_l I_l v_l'+t_l 1$ (physical field notation)
the product and current readings after subtraction have respective
scalar parts $\xi-t_l$ and $-t_l$ up to the error in (6). They may be
defined by subtracting the same regulated representative before taking
either regulator limit. Their difference has sign **plus**. For example,
choosing the separated product's scalar in $B_l$ gives a unit term
$-\xi$ in the charge column relative to this square. Taking $t_l=0$
gives a centered charge column. Even in the second prescription (1)
and (5) are nonzero statements about fields.

For an implementation, at each fixed $l$ take the pure mass lifts for
the two chiral insertions. Their vacuum reading uses just $\nu=-4$
with the full denominator, since the centered mass factors have
integer charge $-2$ each. On the vacuum side of (6) one can therefore
replace the pair by the ordered contacts of [the comparison](contact-limit.md)
on matching profiles wherever its estimates hold. A general real
smooth profile in one of the two balls is a difference of squares
of smooth functions there, by using a bump equal to one near its
support and polarizing. Complex profiles follow by linearity. One
can evaluate the scalar on the original unrotated disjoint pair
since all the physical vacuum readings agree. There is no estimate
uniform in rotation of a shrinking pair at finite spacing in this
argument.

For the variation use the actual normalized current shell on a lift
of (5) **including** the second term, with coefficient choices held
fixed in all differentiations. For a finite linear combination this
is the density identity [Ward (2)–(3)](ward-density.md) on every
sector. The current matrix combines sectors as in
[the signed formula](signed-charge.md), even if the chiral vacuum
pair uses only one. The full vacuum flux vanishes in the limit.
The proof does not assert that a single sector of the unprojected
cubic's bare variation vanishes. A separate comparison to a specific
one-link source would require its tuned column in (5).

In the notation of the common-subtraction question, (6) gives
$(\nu_{\rm prod}-\nu_Q)\Lambda^6=\xi$ **in this separated lattice
prescription**, conditional on the inputs above. It gives no value
for $\xi/\Lambda^6$ in a continuum instanton measure convention.
It also does not identify the partner at $(10,5)$ with a separately
normalized polynomial. For a filtered multiplication satisfying the
associator hypothesis in [the secondary construction](weight-four.md)
the corresponding secondary image has the opposite sign $-\xi X$.
The nonzero input and the independent normalization of that partner
remain necessary for the physical lift.
