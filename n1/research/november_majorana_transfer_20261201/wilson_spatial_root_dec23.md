# Joint physical clovers with a common root on the entire critical cylinder

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14
and C18 at D02–D04 and E10. Human operator Li Botao. OpenAI Codex
GPT-6 /root, 23 December UTC. [Base](wilson_spatial_sum_target_dec23.md).
Use [the physical tests §1](wilson_spatial_physical_dec23.md)
with [the spine (1)–(6)](wilson_spatial_spine_dec23.md).

## 1. A physical cell with all spatial layers in one frame

Use $b=3^j$, $a=1/(36b)$, $N=36b^2$ and $\beta=4/g^2=4\log N$,
with the original physical $Z_1$, negative Majorana exponent,
charge divisor, periodic gauge and spatial spin and
antiperiodic time. Take **every** $|m|\le1/2592$ on the long
periodic cylinders of spine §1, or take a cube with
$Z_2/Z_1\le2$. Include both transverse $F_{0i}$, $i=y,z$.
In a lift take the time interval of physical tests §1 and
$0\le x\le C_R/a$ relative to the common root $o$.
Going from that root to each clover, first follow physical
time, then the $x$ spine at the insertion time, then a tree
in that transverse layer, common to all clovers there.
The paths are ordered in the opposite direction on the
fields. In particular a single tree of this type includes
all $b^4$ sites of a physical cell, with **one** color frame
for that entire cell.

Allow all $k,l,q$ and the gauge multiplications of physical
tests §1 within the interval. Take matching paths on the
two odd tags, with the same time-first rule and arbitrary
instantaneous spatial paths to the common root. The estimates
and subsequence construction there hold with these paths,
including
$$
                     |\mathcal I(\Phi)|
                    \le C_{R,k,l,q}\mathcal T(\Phi).               \tag{1}
$$
In particular this applies to the raw, unmodified four-clover
coefficient and mixed ordinary surplus. Let
$G=\lceil\beta(\log N)^2\rceil$. Restricting every clover to
$x\ge G$ changes (1)'s reading by at most
$$
               C_{R,k,l,q}\sqrt a\,G^{q+2}\mathcal T(\Phi),          \tag{2}
$$
which tends to zero. The estimate concerns that difference,
without altering the physical definition at any cutoff.

## 2. Profiles at a finite set of exceptional times

Use [the series proof §§2–4](wilson_spatial_series_dec23.md)
with the extended forests of §1. Suppose first that the
commuting profiles have arbitrary support in $x$ on at most
$q$ specified times, and only $x\ge G$ elsewhere. Its
counting norm estimate (2) holds unchanged up to a fixed
constant. Indeed, after separating the remainders, use the
projection of spine §1 with the series charge cap. It contains
every list reached through the given total degree. All
remainders split as before, since their prefixes are evaluated
on a single spatial array at a time. The proof of the scalar
correction also allows these prefixes. Off the specified times
use the first line of the bound of spine (1). The second
line costs at most $(C_k')^{2q}$ extra over the complete
trace, with $k$ here the charge cap. The location factor
$D^{M/N}$ is bounded because $M\le C_R/a$ and $|I|$ is at
most polynomial in $N$. These estimates apply also to
polarization since the union of the specified times is
chosen first.

Use the mixed contacts before estimating and Fourier expand
as in physical tests §1. It suffices to treat a product of
unit bounded position tests with $p=l-k$ unmatched ordinary
rows. Expand each electric profile into its two restrictions
$x<G$ and $x\ge G$. The term using only $x\ge G$ satisfies
(1) by the preceding paragraph and the physical norm counts.

In any other term let $r$ be the number of clovers with
$x<G$. Fix each of their times first, allowing coincidences.
For each such clover the counting norm on its one time
slice is bounded by
$$
                 C_R a^2\sqrt{G/a^2}= C_R a\sqrt G .                \tag{3}
$$
Each other clover has full counting norm at most $C_R$,
or at most $C_R\sqrt{a G}$ on at most $2G+1$ consecutive
times. A remaining gluino row summed in time costs at most
$C_R$, or $C_R aG$ on that shorter interval. These are
bounds for the series estimate with the specified exceptions.
No absolute integration of a single gluino propagator has
been used.

## 3. The term with an isolated time

Choose the first of the $r$ labels and call its fixed
time $t$. Separate configurations according to the first
other clover or unmatched gluino within time distance $G$
of $t$, or the absence of any such label. For each $t$
these sets use only products of single-position restrictions.
If the chosen neighbor also has $x<G$ and is one of the
$r$ clovers, its time count drops from at most $C_R/a$
to at most $2G+1$. Thus the total bound after all $r$ time
sums is $C_R^q G^{r/2} O_{R,p,q}(aG)$ apart from the
contact factors. For a remaining clover the bound instead
has the gain $\sqrt{aG}$ by §2. For a gluino it gains
$aG$. All these are bounded by the right side of (2) per
unit product test.

For the last event, keep all insertion positions fixed
temporarily. In temporal gauge the single clover, including
its spatial path, occupies only the slices $t-1,t,t+1$.
Between neutral ends its operator is zero. Indeed the two
ends are invariant under simultaneous site rotations and
the clover transforms in just the adjoint at $o$, which
has no invariant vector. Invariant spatial multiplications
do not change this statement. The vertical stems of all
the other marks in this argument are already removed by
temporal gauge, with a neutral exterior cut retained.

Cut the two adjoining gaps after reserving the occupied
slices of all markers. On each side with another marker
there are at least $G-4$ free steps. If the interval ends
first, that side is already neutral up to the insertion by
the exterior projection. On every available gap split into
the neutral projection and its orthogonal complement. The
term neutral on both sides vanishes as just shown. Every
remaining term therefore gains $\exp(-c(G-4)/\beta)$ from
[the reachable trace (1)](wilson_electric_cylinder_dec23.md)
or its cube counterpart in [energy (2)](wilson_electric_energy_dec22.md).
More explicitly, on a gap of $s$ steps the complementary
sector has Schatten $N/s$ norm at most
$Z_1^{s/N}e^{-cs/\beta}$, decreasing $c$ if needed. Invariant
multipliers can be left at their actual slices, since they
preserve the two sectors and the same estimate multiplies
step by step. The reachable sites in the fixed-position word
are finite in number up to a polynomial in $N$. Only the
roots and individual endpoints of the finitely many split
kinetic plaquettes and gluino rows are needed. All interior
spatial path rotations cancel.

For clarity, expand each temporal plaquette at the fixed
positions into a bounded sum of products of spatial entries
of norm at most one on consecutive slices. In this unshifted
estimate the fixed generator and scaling cost $C\sqrt\beta$
per clover. Combine the original rows by the coherent lift,
use the unrestricted reachable norm on the other marked
steps and the neutral one in the exterior. The total after
division by $Z_1$ is bounded by
$C_{p,q}\beta^{q/2}\exp(-c(G-4)/\beta)$ before the physical
weights. All counts of physical positions are bounded by
a fixed power of $N$. The loss is absorbed for any such
power since $G/\beta\ge(\log N)^2$. This includes the case
of one end at the initial time and the other end near the
exterior. With no other markers the term is zero directly.

Summing the finitely many choices, the assignments and the
absolute Fourier coefficients proves (2), hence (1).
The contact and common subsequence conclusions follow as
in physical tests §§1,3. No assumption about the size of
the physical interval in units of the charge decay length
was needed except the specified macroscopic support.
The time and spatial steps here are consecutive groups.
The fully interleaved digit paths and the remaining planes
in the critical window require further estimates.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
