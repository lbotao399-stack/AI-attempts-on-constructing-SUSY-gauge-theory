# Scientific review of simultaneous equations and order of reduction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E11,
E12.2, E13.2, E14.2, E15.2 and E16.2. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI Codex
GPT-6 /root/folded_review, a distinct same-family internal AI
reviewer. I also reviewed Flux, Pair, Rows, Projection and
parts of the microscopic contact argument.

**ACCEPT [Orders (1)–(5)](overlap_full_action_orders_dec26.md)**
at **5abf7d1955d0baebcec3ca7903501f2fb9090f2a** under the
hypotheses of [Contacts §§1–4](overlap_full_action_contacts_dec26.md)
**8bfeb1bac0f827d795692e19a75b7237e6197959**.
The ten pins match disk and branch
**734808cfde05ac37c1873c650ebc23c34b7702fb**.
The six schedule inputs also match main
**be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**.
Contacts, Projection, Rows and Averaging came after that base.

I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The separation
in (126.22) requires the adjoint Products estimates
here when positions coincide. Keep one ordered transfer,
the original vacuum and all ranks in massless adjoint
Majorana overlap with periodic SU(2) links, four
antiperiodic spin axes and trivial center background.

## 1. Normal derivatives and the original addresses

On one axis choose $k\in A$. Use the common coordinate
$y$ and dual normal coordinates $u_j$ given by
$$
 y=\frac{1}{m_A}\sum_{\substack{i\in A\\\mathrm{positions}}}m_i x_i,
 \qquad u_j=x_j-x_k\quad(j\ne k).
$$
For $i,j\ne k$ the directions in (1) give
$$
 D_A y=1,\quad D_A u_j=0,\quad d_i^A y=0,\quad
 d_i^A u_j=\delta^i_j .
$$
The last symbol is one for equal labels and zero
otherwise. This gives independence in every degree
after omitting $d_k^A$. On restriction, $y=x_k$.
The divided monomial times cutoff of Contacts §2
in these $u_j$ isolates the specified jet with no
Jacobian. The integration variable on the diagonal
is the original common coordinate.

The replacement is in [Projection §3](overlap_full_action_projection_dec26.md)
**477ac56aa43fbedf84ab6a8dc4b367103c7b766b** after the
projection onto the microscopic lift. In a term of
total order $l$ with $h$ normal derivatives the
length factor splits as
$$
 \rho_N^l=b_N^{2l}a_N^h a_N^{l-h}.
$$
This lowers the field top by $h$. Each normal
direction has sum of absolute coefficients at most
$1+|A|$. With $t$ further common derivatives in
$a_s$ units the joint cost is bounded by
$$
 (1+|A|)^h |A|^t \rho_s^{-h}(a_s/\rho_s)^t .
$$
Allow $h+t$ derivatives per original address in
addition to any other prescribed orders. Thus the
loss is still at most $C M_{0,s}^h$ for fixed orders
in the notation of Projection. This applies also
to the new scalar tests and raw equation terms.
Only a fixed number of such requirements is needed
for each finite list.

The original support and every descendant address
remain unchanged. The actual shifts of [Rows §§2–3](overlap_full_action_rows_dec26.md)
**7806c08a6dffa6b42b490cb3f493af8e09f7590b** move the
whole diagonal test together, multiplying its spin
transitions. Neither the relative arguments nor the
coefficients of the derivatives change under a
translation of the root frames. Thus the scalar
average in [Averaging §§1–4](overlap_full_action_averaging_dec26.md)
**e10906b305aa1300233302096970da6d07cef745** uses the
same mesh. A common derivative integrates to zero
on numerical terms after the controlled replacement
of that mesh by the integral.

In a collapse of $B$ the derivative of its common
position is $D_B$ acting before restriction. Subtracting
$m_B D_A/m_A$ gives the first sum in (2).
Substitution in the second line gives
$\partial_{x_i}-(m_i/m_B)D_B$ exactly. Both directions
annihilate the final $y$. These identities iterate by
the chain rule with constant coefficients. A profile
derivative internal to an output label stays in that
label when it is an argument of the next contact.

## 2. Nested representatives and uniqueness

For references $r\le r'$ the inclusion from
[Short §1](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2** acts by
$(a_r/a_{r'})^4\mathcal L_{r',r}$ in the specified
reference units. Its composition with the field
column at $s\ge r'$ is exactly
$a_r^4\mathcal D_s\mathcal L_{s,r}$. It is injective,
and the individual labels in $T$ are kept fixed.
[Equations (15)](overlap_schedule_field_equations_dec26.md)
**674823e519b703f01a1f50f78ac91f3258a65b38** uses all
separated polynomial words at every top. Thus the
intersection of the higher kernel with the included
space is the image of the lower kernel. Extend a
basis of the quotient, keeping the previous lifts.

The charge modulo four of [Words (5)](overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** and
the signed actions of [Reflection §5](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba** preserve
the null condition. The reference maps intertwine
these actions. Conjugating the extended splitting
by each group element gives a complex linear
splitting even for an antilinear action, since
both outer maps then conjugate scalars. Each
agrees on the earlier quotient. The finite average
therefore has that same restriction.

[Products §§2–4](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41** gives the
sublists and graded permutation with the phase of
Reflection (14) used on the full word.
[Translations §§1–3](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e** retains the
scalar columns. In [Limits §4](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336** use the
joint seminorm with the finite extra orders above.
After restriction the new support projection lies in
the intersection of the old ones on the merged set.
A scalar integral on compact support cannot enlarge
the projections onto the other coordinates. Thus the
exterior distance from every original projection,
including all read margins, persists. The small
normal cutoff used for detection preserves it too.

After subtraction of all proper partitions by induction,
only one final block remains. The isolated normal test
and separated connected evaluations of Contacts §2
kill its difference in the fixed complement. With
$W=1$ and a common test of integral one the remaining
number vanishes too. The argument covers a purely
numerical space or an empty one. It proves uniqueness
for any two priorities, and after transporting
positions or enlarging tops by the inclusions above.

## 3. Paths and signs

Each nonzero step consumes at least one original
null position. Its output has the sum of the input
parities and lies in the complement or ends as a
number. If $h_B$ normal derivatives were already spent
on each block $B$, the new output top plus new order
is at most
$$
 4+\sum_{\substack{B\\\mathrm{merged\ blocks}}}
            (w_B-h_B-4)=w_A-
                 \sum_{\substack{B\\\mathrm{merged\ blocks}}}h_B.
$$
This proves the final bound including identity outputs.
A number has no later incident term. A lone centered
null gives zero beside the permitted exterior.

For a fixed partition no path can cross its blocks.
The restricted paths reconstruct the global one by
taking the next step in the block of the highest
priority surviving null. All targets in that block
are then available in their relative order. Thus
there is one interleaving for this priority. An
exchange of two blocks counts exactly all crossings
of their original odd labels modulo two. A numerical
block is even. This gives (4) with no factorial.

For (5), $B$ includes the possibility $B=I$ when
$I$ is nonempty. In the first priority the two
crossings give
$p_2p_B+p_2(p_1+p_B)=p_1p_2$ modulo two.
In the second there is also the initial exchange.
Consequently the two complete sums are
$$
 L_{12}+(-1)^{p_1p_2}H_{21},
 \qquad (-1)^{p_1p_2}L_{21}+H_{12}.
$$
A scalar inner output ends its block and cannot
appear in either $H$. A scalar final output is
detected by the same argument as in §2. For the
empty spectator list both nested sums are zero.
Equality gives (5) in every case.

## 4. Verification and scope

I used **git hash-object**, **git rev-parse**, **git ls-tree**,
**git log**, **sed**, **rg** and **python3 -I -B -W error**.
The [Signs checker](check_overlap_schedule_sign_dec26.py)
**d968b108f09ca719b5b46c71c4764c23c7c2bffa** passed
37,448 ordered products, 9,330 disjoint shuffles and
both mutation controls. The [Equations checker](check_overlap_schedule_field_equations_dec26.py)
**181a9a0ac0cf4287cc869d7ac43f43e6f510dd14** passed
2,670 comparisons.

In exact arithmetic I checked (2) on 2,371 grouped
directions and 5,672 internal directions. Performing
the intermediate diagonal restrictions agreed with
the direct lifted derivatives in 1,701 polynomial
tests. Ignoring multiplicity failed normality in
1,654 cases. I compared direct paths with independent
block paths on 1,768 choices of priority and parity
through five positions. All 64,918 paths agreed,
including 2,858 with multiple numerical outputs.
Separately I checked the two priorities with up to
five additional labels. All 756 direct and 15,624
nested terms had the signs above, including 5,208
nested terms with numerical final output. These
finite checks concern the algebra.

The decision concerns distributions in the fixed
completed prescription, with its stated order of
limits and exterior distances. It supplies no
identification of different bare prescriptions,
Ward normalization, grade change or spectral gap.
This is internal AI review without external human
review or formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
