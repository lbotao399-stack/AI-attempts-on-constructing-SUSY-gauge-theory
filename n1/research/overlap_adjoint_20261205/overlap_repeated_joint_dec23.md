# Ordered odd responses beside a local translation in the overlap measure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
E16 at E08 and E14. Keep [the thermal law and November inputs](overlap_repeated_target_dec23.md),
[the complete ordered identity](overlap_repeated_ward_dec23.md) and
[the local profile comparison](overlap_repeated_profiles_dec23.md) through
**74dfb4ccc6c210c7f3bcf9fc3ca09b10ec2eeb8d**.
Use the positive exponent, $Z_m$ and $\beta^{-1/4}\le m\le1$.
In this note use bounded tests of any fixed finite set of terminal
products. An identity before differentiations are transferred
first uses a smooth terminal test.

## 1. One finite prescription for the two operations

The even stress identity on a word does not immediately hold
with the same terms after moving odd variations across it.
The ordered action polynomial itself varies. We keep this
term and compute a mixed response including contacts.

Use the words of [the difference calculation](overlap_repeated_jets_dec23.md),
including all original elementary and current spectators,
with one chosen undifferentiated gluino singlet without
curvature. Put $Q$ for the number of gluino slots other
than the $k$ equations, $H$ for the total difference order
including any row of the profile calculation, $n$ for
the number of extra ordered odd variations and $d'$ for
the original positions including their profiles. Use joint
test derivatives through $128(d'+Q+H+n+1)$, including
this order on the profiles. All orders and supports are
fixed.

We first allow all the difference words as spectators of
[the action polynomials](overlap_repeated_blocks_dec23.md). On both the
spectator list alone and the enlarged list, use the field
and mixed operations of [the repeated prescription](overlap_repeated_prescription_dec23.md)
and the additional higher-block operations of the block
note. Make the following two specifications.

1. Include each new differentiated singlet in the singlet
   count $z$ and add its **entire** $h$ to the field
   degree of a component containing it. More explicitly
   use, with $h'$ breaking vertices in the component,
   $$
     j=3e+2z+3h'+
        \sum_{i\ {\rm differentiated\ singlets}}h_i+
        \sum_{i\ {\rm higher\ blocks}}(4+\lceil p_i/2\rceil)
                             -4(t-1).                              \tag{1}
   $$
   As in the block note use identity at $j<-1$ and
   $1-T_{j+1}$ otherwise on a nontrivial component.
   This is one Taylor order more than in the difference
   note on the spectator list alone. Use it **also** on
   that list here. The change contributes only on terms
   with a nontrivial field component after subset summation.
   Those terms tend to zero in both prescriptions by the
   same power count. Fully assigned products are unchanged.
2. Add the full mixed differences of the difference note,
   with [the frozen-profile rule (2)](overlap_repeated_profiles_dec23.md)
   on a marked first-order row. These new singlets have
   no clover. A chosen full mixed difference consumes
   every slot of that vertex and the assigned equations.
   They are disjoint from all other chosen pairs and
   from all breaking and clover marks. Use the common
   returns for the comparison in this note. The independent
   return rule also works with its own tensor limits.

The sums over partial slot pairs use original labels and
unremoved equations throughout. For a fixed final matching,
each fully hit differentiated vertex independently gives
the sum of its original term and its mixed difference.
The old mixed subset inversion is unchanged since a hit on
such a vertex is never a breaking or clover mark. On a
partly assigned vertex no full mixed operation is possible.
The field subset sum still gives its one component remainder
with (1), independently of the mixed assignments. The higher
blocks have the same relative-coordinate jets as before.
Their profile displacements do not enter any differentiated
vertex operation. Thus staged inverses for the slot
operations still terminate by degree and cancel for nested
steps, even when a residual edge at another vertex makes
some choices unavailable. The relative block operations
are applied once on the already specified action blocks.
All added coefficients have the range bounds in the
respective notes. In particular at each fixed order
their extra physical range tends to zero.
Use the cutoff polarity polynomials only in added coefficients and in the estimates, with the exact terms retained in every untouched row.

## 2. Uniform mixed estimate

Use exact equation contacts before the covariance replacement.
Every shifted slot expands into entries within its stated
range. At a partly hit vertex its equations each fix one
site after the offset is chosen. Each vertex in a connected
component costs at most its previous price times $a^{-h}$
and powers of $\beta$. Hence the component exponent before
field remainders is at least $-j+2(z-z')$ for $z'$ actual
decorations. The two powers left by (1) cover every component
with intervertex edges. Spectator loops vanish as before.
Higher blocks keep their internal contractions. An isolated
block of length $p\ge2$ with $q$ assigned equations retains
the gain $1+\lfloor p/2\rfloor-p/2+3q/2$, at least one
by parity. All differentiated vertices with no remaining
edges are fully hit and now cost only $a^4$ per anchor up
to polynomial factors, by their independent test and profile
differences. Fix their positions and paths first. The extra
short returns are local coefficients, and each original
equation path or inverse is a fixed carrier. One may cancel
a common outer frame before this step.

The [one-hit counting argument](overlap_repeated_bound_dec23.md) therefore
applies without change of its powers. An isolated unattached
moving adjoint is negligible by [the cut estimate](overlap_repeated_endpoints_dec23.md).
Attachment to any fixed path endpoint gains at least one
power. An unattached group with a one-hit factor has gain
at least one by the explicit proximity remainder at weight
at most four, or by the raw count above four. Pairs made
only of clovers cost zero powers. Thus all terms with a
higher block, a residual edge or a one-hit factor together
cost at most $Ca\beta^D$ on the indicated balls.
The localized kernel and fixed derivative estimates have
exponential error paying every added fixed power of $N$.
All original convolution derivatives use the same fixed
Hölder estimates, with the inserted short returns outside
the cuts. No product of absolute values of all paths of a
polarity polynomial is needed.

In the remaining terms with $r\ge1$ breakings each has
three equation partners. Its weight is $a^4$ and its
coefficient has an explicit $g$ from the cubic. The
sum of absolute coefficient bounds over the offsets at
fixed anchor is bounded uniformly after that factor
is removed, by [the marked kernel bound (1)](overlap_edge_segments_dec23.md).
All their transports have norm one. The fully hit
differentiated vertices cost $a^4$ with bounded coefficients
by the Taylor differences and the summable tail (3) in the profile note.
For fixed such placements and offsets, sum all remaining
clovers with the given test and use their bounded second
moment as in the difference note. Cauchy–Schwarz and
the other absolute coefficient bounds then give $C g^r$
including the terminal multiplier. No independence of these
coefficients and the clovers has been assumed. This estimate
is sufficient here and seeks no rescaled triple limit.
All remaining terms have just currents and the spectator
fields. Their limits are the difference and profile rules
already proved, since increasing the field Taylor order
does not affect that limit.

The derivative budget of the block note covers the old
operations. Adding $H$ to component degrees costs at most
$H$ additional derivatives; all differentiated full mixed
operations together cost at most $H+1$ further test
derivatives for their leading terms. The doubled clover
estimate costs at most $16d'+32$. The indicated norm also
pays for the independent central differences. Thus every
bound here is uniform at the declared masses. The exterior
sign is unchanged when two extracted pairs are interchanged.
Complex conjugation of component tests and tensors conjugates
each matrix and scalar in the prescription, with reversed
factor orders if an adjoint is taken. The Taylor masks are
real. No Hilbert-space adjoint statement is used.

## 3. The mixed stress and current identity

Let $O$ be the original spectator prescription of §1.
Let $O'$ denote the prescribed sum over a marked slot
at the selected vertex for the first row of the profile
note. Use $\delta$ for the full even physical displacement,
$\delta_{\rm slots}$ for its selected slot terms on $O$
and $\Delta=O'-\delta_{\rm slots}O$, with the field
order (1) on both sides. With $W_n$ from the ordered Ward
recursion, the exact normalized identity is
$$
 \begin{aligned}
   \langle q_1\cdots q_n O'\rangle
     &=\langle W_n O'\rangle\\
     &=\big\langle\big[(\delta S-\operatorname{div}\delta)W_n
                              -\delta W_n\big]O\\
     &\hspace{12mm}-W_n(\delta-\delta_{\rm slots})O+
                                             W_n\Delta\big\rangle .
 \end{aligned}                                                       \tag{2}
$$
Indeed first transfer all odd derivations in their original
order and then integrate the even variation of $W_n O$.
In particular $-\delta W_n$ is required even at $n=1$,
where it is $-\delta(q_1 S)$. The first term of (2)
uses every term in [the actual stress formula](covariant_translation_stress_dec09.md)
including (8), (21) and the last line of (23).
The other variations differentiate the exact action and
source terms of the preceding steps, including the
coefficients of the old contact prescription.
Apply the product derivative to the smooth weighted coefficients. The products with the log derivatives extend through zero by the flat-boundary argument of the higher-block note §1, also after this one additional derivative.

Use $\Delta_n(O')$ for the difference prescribed in
[ordered Ward §2](overlap_repeated_ward_dec23.md) on the **original list**
for $O'$ with the operations of §1. Explicitly take every
monomial of $W_n$ times the already prescribed $O'$ and
subtract the prescribed expression of the enlarged monomial
and original marked spectator list. Never apply the spectator
operations twice. The difference uses the same assigned
labels, the two relative orders in the action expansion and
the finite rules already given. Then (2) less $\Delta_n(O')$
has the following limit:
$$
   (-1)^n\left(\int h\,dg\right)
     \mathcal J_{S_1\cdots S_n+{\rm loc}}
       [(\partial^{\mu_1}\xi_1)^T C,\ldots,
        (\partial^{\mu_n}\xi_n)^T C]                               \tag{3}
$$
with the **additional** difference rules on the spectators
and replacement (6) of the profile note on the chosen
vertex. Here $h$ is the terminal test, $dg$ product probability
Haar and $S_i$ a supercurrent in the original profile order.
Use the same equation-first $-C^{-1}$ and all exterior signs.
A nonzero answer requires $k=Q+n$. Indeed by §2 only the
all-singleton current term survives, with the displayed
sign from summation by parts. The centered profile differences
converge on the stated balls. This gives an $o(1)$ error in
(3), including the extension of the combined expression
to bounded terminal tests by the finite transfer. No bound
on (2) without its local terms removed is implicit.

For the third row in (1) of the profile note use the
full mixed bracket in (2) with its zero divergence and
its own $\Delta$. The proof gives (3) with the third
profile contact on the chosen slot. Directly using the
second row as a marked insertion in the first line
of (2) gives its Dirac contact. Hence the local comparison
including the asymmetric spinor term still holds in the
presence of these ordered odd responses. This does not
identify $\delta W_n$ alone with an improvement.

Take the nonzero $n=2$ current measurement of
[ordered Ward (6)](overlap_repeated_ward_dec23.md). Add in a third disjoint
box the displaced two-gluino singlet with its two equations,
the linear test of the profile note and a smooth unit
displacement there. Take its active direction spatial.
Use a product test and terminal one. By support no mixed
assignment connects this last box to the earlier ones.
Moving the even two-equation group to its own box changes
no sign. The common answer is exactly the previous
nonzero reading times $-\int f(X)\,d^4X$, while the
independent answer is zero. This is local distributional
compatibility at fixed orders. The isolated stress,
renormalized critical functional and physical charge
algebra are still unresolved.

## 4. Restriction and independent breaking sources

The repeated breakings in §§1–3 can occur already in the
spectator, independently of any singleton in the transferred
action. Insert a fixed list of $r$ such breakings into $O$
and the same list into the marked word. Use their original
site weights and the same repeated prescription throughout.
Keep $Q$ exclusive of their gluinos as in that prescription.
Include their positions in $d'$ and allow the joint derivative
order $128(d'+Q+H+n+3r+1)$. This pays for the additional
$3r$ slots, the $3r$ extra field degree and the $32r$
term of the repeated estimate. At fixed cutoff all derivatives
in (2) act also on these factors and their local corrections.
The weighted extension through zero in §3 applies at every
fixed number of these additional force derivatives.
After transfer, each prescribed monomial with $s$ singleton
breakings now has $r+s$ breaking vertices. The mixed and
field subset sums of §1 depend only on this enlarged list.
Its higher-block and residual terms have the same gain as
in §2. Without those terms or a one-hit factor, every
breaking must be fully hit. The last estimate of §2 costs
$C g^{r+s}$, uniformly at fixed orders, including the new
marked product. Hence for $r>0$ the corrected limit of (2)
is zero. Equation (3) is the $r=0$ case.

Here is the precise restriction statement for this family.
Choose a finite list of independent source labels. For each
sublist in its induced order take its own coefficient by the
rules of §1. Form the finite sum of these coefficients with
the ordered monomials of their source labels. Use exterior
variables for odd spectator slots, commuting variables for
even insertions and keep the ordered response labels as
words, before imposing any bracket relations. One may use
distinct labels for repeated instances of the same test.
An even marked displacement is optional. Without this mark
use the unvaried identity of the Ward note with the field
order (1). With the mark and no odd labels take $W_0=1$,
so that (2) is the profile identity.

Setting a source to zero removes the summands containing it.
For a surviving summand neither the possible pairs nor the
block partitions contain that label. Its component degree
(1), pair ranges, relative jets and profile subtraction use
only labels actually present. In particular the test norm
order is an estimate and never enters a counterterm. The
ordered recursion starts again at $W_0$ on this sublist,
with parity given by the number of earlier retained labels.
Thus each surviving coefficient is exactly the one constructed
on the smaller list, even before taking the limit. When the
chosen vertex is omitted its variation is absent as well.
This is restriction of sources, not deletion of a factor from
an already contracted coefficient.

Exchanging spectator slots transports each partial matching
with its exterior permutation sign. A reversal within a field
pair uses the skew covariance. The mixed orientation stays
equation first. Adjacent odd response labels instead satisfy
the ordered exchange of the Ward note. Indeed after expanding
the two orders by its recursion, the all-singleton terms
cancel after the exchange, since their extended contact
operations are relabelled together. Every remaining term has
a higher block and hence the §2 gain, also with the mark.
The removed local terms retain their full ordered sum. For
complex conjugation take the conjugate test and conjugate
tensors, including the charge matrices and spin maps, in
the component frame. Conjugation commutes with the real
masks, differences, signs and scalar weights, and with the
coefficient integral in the real normalized gauge law.
The conjugate of a product in reversed adjoint order also
carries the corresponding exterior reordering. These are
coefficient statements. They give neither a Hilbert-space
adjoint nor convergence in the number of source labels.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
