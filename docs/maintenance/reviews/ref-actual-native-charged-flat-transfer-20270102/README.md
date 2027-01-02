# Exact charged same-side ideal jet multiplier from the original native arm

This uses the ACTUAL Hove/Fir forward free moment supplier.
It completes the flat relevant diagonal blocks for the new
same-side charged jet space, not a numerical fitted curved
source bound or a full native replay.

## 1. Exact original forward arm input

In the native extraction at 986dd35e... plus #1639 overlay
886cfeab..., Hove/Script.lean proves aim_o and dusk_i for
both values of b, via actual Fir.arm/paint and the original
positive alias muff cutoff. Hove/Bird.lean view_P states
literally for F(d)(x)=portR j G M b d x i k, j>=4, odd L:

   sum_x F([])(x) = lace 0 L * binV b(i,k),
   sum_x F([a])(x) = 0,
   sum_x x_t F([a])(x) = 1_(a=t) lace 1 L * binV b(i,k).

Tap/Mirth.lean defines lace D L = sqrt(L)/L^(D+2).
Thus l0=lace 0 L=L^-3/2 and l1=lace 1 L=L^-5/2.
Fir/Prong.lean angle b = if b then Aop else 1-Aop;
Hove/Script.binV b=1-angle b. False selects the original
upper half, true the lower. Hove/Bird.binA tensors this
actual spin projector with the color identity.

Equivalently the exact analytic cover moment symbols
A_b(p)=paint b j L M 0 [] p and
B_b^a(p)=paint b j L M 0 [a] p at zero are

 A_b(0)=l0 P_b,     B_b^a(0)=0,
 derivative_t B_b^a(0)= i 1_(a=t) l1 P_b.               (1)

These equalities follow from aim_o and dusk_i, where the
nonzero-alias derivative vanishes because muff has at
least a double zero. They are NOT a claim that momentum
zero is a physical AP torus eigenmode, or that the
native Paper centered block of ratio three is this
different native blocking map. Hove/Curb provides the
actual signed cover-to-periodic moment comparison with
the original tail, so a finite source must use its
correct period/lift budget.

## 2. Exact same-side source transformation

For a fixed same-side physical skew jet K0 and first
endpoint coefficients M_a, N_a=-M_a^T, the two-arm
Taylor output must have the same literal congruence
rather than the mixed-adjoint chipF. In linear exterior
source variables the local ideal polynomial symbol is

 F_b(p,q)= A_b(p)^T K0 A_b(q)
    + sum_a B_b^a(p)^T M_a A_b(q)
    - sum_a A_b(p)^T M_a^T B_b^a(q).                    (2)

Tensor all arm matrices with the identity original color
slot map. This is the same three-term degree<=1 pattern
as Hove/Cite.chipF, with both arms in the SAME half and
transpose in place of the mixed adjoint. It is the
ordinary transformation of K by linear creation/reader
substitution: sum K_ij r_i r_j/2 becomes
sum (W^T K W)_kl r_k r_l/2. No extra quadratic Wick
contact arises because all r_i are in the actual
isotropic reader algebra. In the annihilation convention
the ket matrix is conjugated in both legs: equivalently
replace both A,B by their conjugate at reversed Fourier
variable, so the spatial coefficient convention is
preserved. Without reversing the Fourier variable the
i derivative sign in (1) is conjugated too. This is the
ordinary coefficient reindex for real-space removal,
not an extra physical AP phase. K0^T=-K0 ensures
F_b(q,p)=-F_b(p,q)^T exactly.

At the flat zero jets P_b^T=P_b and K0=P_b^T K0 P_b,
M_a=P_b^T M_a P_b, including true invariant color.
Using ONLY (1),

 F_b(0,0)=l0^2 K0 = L^-3 K0;

 (1/i) partial_(p_t) F_b(p,0)|_0
    = l0 l1 M_t + (1/i) (partial_t A_b(0))^T K0 (l0 P_b).

Similarly the q derivative has -l0 l1 M_t^T and the
corresponding K0-dependent term, fixed by skew symmetry.
Project the displayed first moments back to the admitted
same-side half. Thus the transformed first-jet block
has diagonal multiplier l0 l1 = L^-4. A possible
off-diagonal source from K0 is RETAINED. The mixed-only
Hove.Canon.lendP proof does not automatically remove it
for the new same-side sectors.

## 3. The projected ideal off-diagonal is in fact zero

On the literal cover at r=0 the same-side projected
first derivative of A_b also vanishes. This can be
established from exact source parity, not a guess from
continuum dimensions.

Write Gamma=grading in Fir/Graph. Fir/Hearth proves b_odd
and mix_neg. The same alias relabel l→-l on the complement
of zero and Fir/Muff.muff_even give extras(-p)=-extras(p).
The original ds is odd (sine), while D, Cminus and bloom
are even (cosine, squares, centered muff). Every term
in Fir/Navel.mass is therefore even, and shell is even
and skin odd directly by its definition. Fir/Graph.bar
and zenG give bar(-p)=Gamma bar(p) Gamma, hence the same
identity for bent. In Fir/Prong.chief every zen factor
changes sign and every scalar factor is even; angle
commutes with Gamma. Thus chief(-p)=Gamma chief(p) Gamma.
For nonzero aliases the exact Fir/Prong.ray has the
same property under p→-p,l→-l using alias_reverse
(odd L), mix_neg and the even muff. Fir/Flash.paint
with r=0 and [] has mode=1 and listChip=1; relabel
the entire finite alias sum. This gives

 A_b(-p)=Gamma A_b(p) Gamma.

The native holomorphic arm is analytic at zero, as
in Hove/Script. Differentiation gives
A'_b(0)=-Gamma A'_b(0) Gamma. Because P_b is one
eigenspace projector of Gamma, P_b A'_b(0) P_b=0.
Consequently the K0-dependent term displayed in
Section 2 has zero projection to the same-side
retained first moment. In the conjugated lower
reader convention the same conclusion holds, since
Gamma and P_b are real and the sign reversal of a
zero same-side block is immaterial.

Thus on the actual retained same-side projected jet space
at zero wave, the ideal free map is DIAGONAL:

  (K0,M_a) -> (L^-3 K0, L^-4 M_a).

For an unprojected output keep the off-diagonal term of
Section 2; this proof does not claim A'_b(0)=0 as a
whole spin matrix. It also does not set the coefficient
of a gauge-dependent derivative jet to zero.

After dividing out engineering L^-3,L^-4 rates, the
projected flat charge blocks are exactly identity.
The remaining source requirement is a genuine same-law
bound comparing actual measured charged source jets to
these blocks with the original rooted wave/force and
true support masks. The known Brood/Work.turn_F finite
triangular-perturbation receiver may be useful if
additional invariant derivative channels are kept.

## 4. Actual backward same-side source identity, including both orientations

Buffered/Subst.lean byMode is the literal composition
trailK(switchG)^-1, actual Peaks.cloth on unionP z,
coat(patchQ G), and feeL b (the actual wave factor).
Its native tickF, carried_up and carried_down prove
that these images preserve the original creation and
removal halves; sub_put and sub_take give their exact
CAR operators and sub_mul holds on all Fine supported
operators. Consequently the quadratic same-side mark
has the exact product of the two ACTUAL byMode
operators (one chirality only) before the original
forest/gauge conditional average in Buffered/PreSupport
and Buffered/PushMark. The original -6 contact has
already been represented in physical sigma variables;
it is not added at this step. Both paths and complete
halo reads are retained. This exact backward receiver
is already available independent of the mixed-only
forward marker basis, and does NOT give a left inverse
on complete arbitrary raw marked words.

The zero Fourier first-column moment of the **backward**
flat kernel is consistent with the forward diagonal:
Fir/Esc money(j,L,l,0)=L^-1/2*muff(j,L,aliasAt(0,l)).
Fir/Muff.alias_muff shows all nonzero aliases vanish,
and muff_zero gives one at l=0. Fir/Esc trident has
the actual unitary L^-2 alias normalization, and
Fir/Cue.brix_scale yields the physical first column
trident*sprig. At p=0 every within-cell row is thus
L^-5/2 times the spin/color identity. There are L^4
offsets, giving sum L^(3/2) per physical reader and
L^3 for a pair over the unrestricted cover with
the actual coarse root fixed. This is the reciprocal
of the forward L^-3 free moment and is not an
assertion of a uniform AP-periodic row sum at a seam.
Actual finite wave factors feeL, physical AP sign,
retained derivative/color matrix and source shape are
not replaced by this free scalar.

No physical mass gap, no formal replay of modified
native source, no score.
