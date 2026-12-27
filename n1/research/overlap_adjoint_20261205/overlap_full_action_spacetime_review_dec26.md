# Scientific review of spacetime covariance and the invariant subspace

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D12, F05, F06, F07 and F10.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. My earlier reviews
include Contacts, Outer, Positive energy and Covariance.

**ACCEPT [Spacetime §§1–4](overlap_full_action_spacetime_dec26.md)**
at **96ff6408c49d9aea6939e35f77c443f345327355**
under its hypotheses. I checked the ten inputs at
**9a76333c4bc07a27cc1643f94fd1097ed95661c1**
and [Lorentz](overlap_full_action_lorentz_dec26.md)
**3e5bd0792d09db3db8eb099817aa2d5e602147a3**.
All eleven match **4bd294fc808f7016470d5afcff89b5383b3f1b78**
and disk. The six older inputs match main
**82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The distinct sites
in (126.22) are separated. Internal coincidences use
the cited adjoint results.

## 1. Continuation and signs

Use the selected massless adjoint limit with $e=0$
and the onto map of [Covariance §4](overlap_full_action_covariance_dec26.md)
**1557853631869268666bd7bf68d3ff42cfce6106**.
For fixed $s>0,\mathbf y$ both compact representatives
in (1) admit a common positive cone. Shrink the
strip of Lorentz (5) until $p=s\cos u+y_\parallel\sin u>0$
for the real part $u$ of the angle. At imaginary part
$b$ the real part of the spectral exponent is
$$
 -p(\cosh b\,H+\sinh b\,P_\parallel)
                 \le -p e^{-|b|}H .
$$
The margin is strictly positive on compact subsets.
It absorbs every polynomial in the translation
generators by [Positive energy (4)](overlap_full_action_cone_dec26.md)
**bcb145815c642316efb7af87b585df84a3adaf51**.
At $b=-\beta$, $u=0$, the two rotated arguments are
$sC-\mathrm i y_\parallel S_\beta$ and
$y_\parallel C+\mathrm i s S_\beta$. This gives
both minus signs in (2). On the real translation
parameters the corresponding map is
$$
 (t,y_\parallel)\longmapsto
 (Ct+S_\beta y_\parallel,Cy_\parallel+S_\beta t).
$$
Density is used after reaching the unitary axis.
Joint spectral calculus gives the heat generator,
the boundary spatial unitaries and the two-sided
comparison with $H$ including its kernel. The
comparison is pointwise, hence works for every
power in §1.

## 2. Charge domains

The displacement of Lorentz §2 uses $\mathsf M_{k4}$
for the spatial coordinate $k$. In
[Algebra (38)–(39)](overlap_supercharge_algebra_dec25.md)
**5d6e73239bb2937d3225e85794f27910c7446791**
the profile gradient and vector index contract
invariantly. On the remaining chirality
$\mathsf S_{k4}=-\mathrm i\sigma_k/2$ with the
matrices of [Charges (5)](overlap_physical_charges_dec25.md)
**3748d6370edb846beba2f360eb611057151418b2**.
Thus the matrix for conjugating the charge rows
at imaginary angle is
$$
 d(g^{-1})=\cosh(\beta/2)1-\sinh(\beta/2)\,
                                  \mathbf n\cdot\boldsymbol\sigma .
$$
Conjugating the spin matrix of Positive energy (2)
by this matrix and its Hermitian adjoint gives
exactly the transformed generators in (2) of
Spacetime. For successive actions $U(g)U(h)$ the
initial row first takes the coefficients of
$d(h^{-1})$, then those of $d(g^{-1})$. Their
product is $d((gh)^{-1})$.

For [Rotations (28)](overlap_rotations_dec26.md)
**85f13a2f3805d247d5966581607b14f31523f1a6**
choose a common margin for the list and the
enclosing shells. Continue the two scalar pairings
with $Q_\alpha^*$ on the fixed test and $Q_\gamma$
on the original input. This avoids applying an
unbounded charge to the complex orbit. At a boost
the identity extends in the graph norm of $Q_\alpha^*$
by Positive energy §3. The right side is bounded
in the norm of the test, proving membership in
$D(Q_\alpha^{**})=D(Q_\alpha)$. Positive energy (5)
and §1 extend the equality from the heat core to
$D(H^{1/2})$. Duality on this invariant domain
gives conjugate coefficients on the adjoint rows.
No equality of maximal domains of arbitrary sums
of closed charges is required.

## 3. The projection and its Lorentz action

The oriented coordinate cones now hold on the
entire space. With identity in place of the two
old projections, [Outer (2)](overlap_full_action_outer_dec26.md)
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**
is the actual expectation on every real overlap.
The tubes in [Projection (4)–(6)](overlap_higher_projection_dec26.md)
**b10f9f6848ef295404d57761261cc4d8e24e401d**
then glue by uniqueness. The opposite-normal sign
on odd words and even reflection characters survive
the change of products. The radial operator in
Proposition 2 annihilates $r^{-3}$ and sends
$r^{-3}\log r$ to $-4r^{-5}$. For the even
trivial character the leading angular differences
cancel in the sum over axes. The proof needs only
the cone, fixed compact margins and these word laws.

At distance $s/2$ on each side, the product of
the odd bounds is at most $C s^{-3}\log s$.
The even complementary product costs $C s^{-2}$.
The invariant term is constant under the heat
and tangential factors. The choice $s\ge r/2$
gives (4) by the finite axis cover, comparing
perpendicular axes along their sum and opposite
ones through a third. Independent fixed shifts
leave the limit unchanged. Along positive time
the heat limit gives the displayed projection.

For any normal transport the time form by a
proper rotation. The spatial stabilizer intertwines
the time reflection. For perpendicular $a,b$
take a quarter-turn $u$ carrying $a$ to $b$.
Reflection conjugates $u$ to $u^{-1}$ by
[Angular §1](overlap_full_action_angular_dec26.md)
**c8fba3ce8c9d555f1e94685377ab3d878ab79918**.
On even lists
$$
 \Theta_a\Theta_b=\Theta_a u\Theta_a u^{-1}
                =u^{-2}=u^2=\Theta_b\Theta_a .
$$
The last equality uses trivial action of a full
turn. Thus for $B=A-\Theta_a\Theta_b A$ the
two positive forms on $B$ are negatives of each
other. Both projected vectors vanish. Independent
shifts into the required halves permit testing
against every $W$, so $L(W,B)=0$. Two such half
turns sharing a perpendicular axis produce the
desired plane rotation. The odd case already has
zero limit. This proves invariance on one input
alone, a stronger fact than simultaneous covariance.

Testing with all positive words gives the projected
identity for small real angles. Lorentz (5) permits
continuation with the bounded projection in front.
Density and adjoints give both orders in (5) on
the full space. Positive energy (5) kills every
invariant vector for both rows, so their ranges
are orthogonal to the invariants. Moving the shell
with its input proves (6).

## 4. Checks and scope

I used **git hash-object**, **git rev-parse**, **sed**,
**rg**, **python3 -I -B -W error** and
**python3.13 -I -B -W error**. Checks for
[Rotations](check_overlap_rotations_dec26.py),
[Algebra](check_overlap_supercharge_algebra_dec25.py),
[Cone](check_overlap_forward_cone_dec26.py),
[Sectors](check_overlap_clustered_sectors_dec25.py)
and [Current limits](check_overlap_charge_limits_dec26.py)
passed. Exact controls covered 420 strip values,
including 140 imaginary angles, 14 individual spin
transformations and 196 ordered compositions.
Reversing the boost changed 87 imaginary-angle
values. Dropping complex conjugation changed eight
spin tests and reversing composition changed 144.
I checked 180 reflection differences and plane
rotations and the two odd radial identities.

These controls are finite. The conclusion uses the
selected limit and the cited analytic hypotheses.
Decay to the invariant projection proves neither
rank one nor a strictly positive spectral gap.
No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
