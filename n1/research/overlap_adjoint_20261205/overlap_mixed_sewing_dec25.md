# Joint variation with all physical gauge coordinates retained

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [density (1)–(3)](overlap_mixed_density_dec25.md)
through **8026e619bf39d9c19b453790900d3aaf818d59da**.
We extend [angles (1)–(3)](overlap_spectrum_angles_dec25.md),
blob **adbbd09d7f19999bfd1356b3c84a31726c380523**,
to a ket with arbitrary spin-color slots and a full
set of additional gauge arguments. In particular
gauge invariance of a row **separately** will not be
needed.

## 1. A measure with two sets of arguments

Let $s$ be the largest of the fixed nonnegative
observing levels. Write $A$ for the history from $s$
through zero in density §3, including all links, frames
and reference choices on these steps. The columns
$B_{l,s}$ for $0\le l\le s$ are functions of these
arguments. Write $W$ for the measured graph of
angles §1, obtained from the actual microscopic
links. Its grid width $h=3^k$ is the first with
$ah\ge y^{-3}$. Use a fixed polygon family with the
common lifts and margins there. All fixed positive
measured widths occur above this grid eventually.
A crucial incidence is
$$
             h\mid L^{N-s},\qquad \Lambda_{L^{N-s}}\subseteq
                                                \Lambda_h,        \tag{1}
$$
where in (1) $\Lambda_u$ denotes the microscopic
sites divisible by the **width** $u$ in all coordinates.
Indeed $a L^{N-s}=a_s>0$, $ah<3y^{-3}$ and both
integers are powers of three. The centered auxiliary
blocks embed a root at $L$ times the parent position
in child coordinates.

Insert the current and pair marks at $t$ in the
prescribed scheme, then transport the output ket
to $s$ with the same history, without pairing
against the last bra. This gives a vector measure
on $(W,A)$ after adjoining the elementary and gauge
lists. Denote it by $\nu$. For the elementary list
allow the full set of [contacts §1](overlap_spectrum_contacts_dec25.md)
and its actual noise. The gauge list is
[widths (1)](overlap_division_widths_dec25.md)
at all its observed widths. Use the centered rule
of [combined (4)](overlap_division_combined_dec25.md)
or any of the whole prescriptions of
[raw §1](overlap_mixed_raw_dec25.md).
Use fixed ordered coefficients, at unit test bounds,
with $b$ total labels. For orientation, the elementary
variables precede the current and pair variables and
the remaining output variables, with permutations as
in [birth §1](overlap_division_birth_dec25.md).

Let $\nu_{s,N}$ be the measure on $A$ of density §3
with $\mathcal H_{s,N}$, including the current and pair
labels alone and keeping the whole output ket.
Write $H$ for fine product Haar and
$\bar E,E,\widehat Z$ for the same gauge means,
large-width exponential and discrete elementary
polynomial as in angles (1). Then in the order of
their respective source labels,
$$
 \boxed{\displaystyle
 \left\|\nu-\bar E\, W_*(\widehat Z E\,dH)
                                    \otimes\nu_{s,N}\right\|_{\rm TV}
 \le C_{b,d,s,B}\!
       \left(y^{-1/100}+L^{-(t-1-s)/20}\right).}                    \tag{2}
$$
The coefficient norm in the variation is the output
Hilbert norm. Constants can depend on the prescribed
graph, fixed stencils and numbers of anchors. Products
of forms in (2) are to be read with left sources.
There is no independence claim on the input gauge
law.

## 2. Reductions before the gauge averaging

At the output $t$ use the current and pair operator
of birth (2) with the **ket** as its range. The proof
of that estimate used norms of strings of unit
letters before the bra, hence the same bound
$e^{C V_t}$ holds here. Transport to $s$ is contractive
by variation §3. These operations and the additional
variables in $A$ are conditioned on the first output
and later choices in [Fourier (3)](overlap_division_fourier_dec25.md)
with blob **09baae0e88e4283b77593fab9511b444aa374ec3**.
They use no revisited microscopic bonds. Substitution
at a link-dependent history is always made before
the corresponding integrations.

By raw (2) the error in reducing to the centered
rule costs at most $C_{b,d}a^{\varepsilon/4}$,
also with the gauge averages by their fixed bounds.
Use contacts (2) in the full variation, with the
preceding operator norm, to reduce to $\widehat Z T$.
The error in this step is at most $C_b y^{-1/100}$
with the stated onsets. This is before any choice of
test on $A$. The small gauge averages, including
the transition range up to $h$, can now be replaced
by their unmarked means by widths (2) and angles §1.
Indeed the variance estimates there are against
$|\rho_t|$ before this operator, and the additional
probability kernels integrate to one. The rotation
bound on $\widehat Z$ is still valid since the
operator norm bound is uniform over all rotations.
These replacements cost at most $C_b y^{-5}$.

Let $\sigma$ be the resulting measure on the
microscopic links and $A$, prior to multiplication
by $\bar E,\widehat Z,E$ and projection to $W$.
Precisely it is $d\rho_t$ acted on by the marked
operator and substitution just described, with
the additional draws and then projection to these
arguments. Its marginal on $A$ is the measure
$\nu_{s,t}$ defined with $\mathcal H_{s,t}$.
Its variation at a fixed coefficient is bounded
by $C_b K_t'e^{C V_t}$. For the full site rotation
group it is equivariant. The marks contract color
at their own site and the conditional sampling
is equivariant. On the output ket the action is
the exterior power action at the $s$ sites, unitary
also on the direct sum. Thus its variation is invariant.
Rotations away from $\Lambda_h$ fix $A$ and act as
the identity on the output slots by (1). This is
where one must use the alignment of the two grids.

## 3. Retaining the history in the Haar replacement

Use the rounded endpoints $S$, connectors $T_v$,
enlarged product map $D$ and averaged polynomial
$H_{k,S}$ of angles §§2–3. In this paragraph $D$
is that map alone. We show
$$
       \|(D,A)_*\sigma-D_*H\otimes\nu_{s,t}\|_{\rm TV}
                                                \le C_b y^{-10}.    \tag{3}
$$
Beforehand, averaging the lower tree edges off
$\Lambda_h\cup S$ is exact, also against any bounded
test on $(W,A)$ with values in the output dual.
The rotations fix both the test arguments and the ket.
The chain from each extra endpoint to its corner
has the fixed product $T_v$. All rotations internal
to the chain and all off-chain branches are therefore
integrated as in angles §2. This gives $H_{k,S}$
for either measure, with the same fixed endpoints.

For (3) perform the replacements in the order of
angles §3. On the single-use runs of nonaxial or
off-grid representatives, Fourier (3) holds in
variation retaining the conditional data. Its output
is the whole level-$t$ ket. Acting by the marked
operator and the later substitutions, averaging the
later choices and retaining $A$ therefore costs just
the factor $C_b e^{C V_t}$. This argument tests each
replacement with all remaining variables. It also
applies to the long grid subintervals using Fourier (6).
With exponent 30 the total cost is bounded by
$C_b(1+y^{13})K_t'e^{C V_t}y^{-30}$.

The exact short-edge arguments are valid with $A$.
An endpoint off all grid lines rotates independently
with $A$ and the ket fixed, so its sole remaining
product is independent Haar after the polygon
replacements. A short nonempty grid subinterval at
a rounded extra endpoint has one interior endpoint
of the unsplit grid edge, off $\Lambda_h$. Each
such interior vertex occurs on only one short
subinterval, since $h>2h_*$ and the distinct fixed
vertices have positive separation. Integrate at
these vertices, keeping all grid corners fixed.
This gives joint Haar times the marginal on $A$,
even if many intervals end at the same corner.
All other products at that stage are compositions
or the already independent Haar draws. This proves
(3), with all duplicates and reversals restored.

It remains to multiply the **difference** in (3)
by $H_{k,S}$. Its variation is invariant under the
remaining rotations acting on both arguments. Indeed
both measures transform by the same unitary at the
output, and the marginal $\nu_{s,t}$ transforms that
way under the induced site group. The averaged
polynomial is independent of the additional history
argument. Thus its rotation mean in the absolute
coefficient norm costs at most the bound of
[forest (2)](overlap_division_forest_dec25.md)
for its tree part, by inserting the previously
averaged rotations and using Jensen's inequality.
The remaining comparison coefficients are bounded
at the fixed degrees of (2). The same argument
applies to the products under Haar. The gauge
exponential $E$ costs at most $e^{C_B R_g}$.
After multiplication and projection this yields
the comparison to the product in (2) with
$\nu_{s,t}$. Replacing that last marginal by
$\nu_{s,N}$ uses (1) of density, the same Haar
bound and normalization of the conditional laws
on $A$. This proves (2).

The estimates compare actual **joint** measures.
In particular a later gauge-dependent row can couple
the two sets of arguments without any factorization of
that row or any independence hypothesis on successive
measurements.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
