# Exact triangular two-site native marginal on a two-line positive cluster

Research algebra improvement of packets135–136 and actual joint source137.
This directly addresses near-degenerate positive height clusters even
when each distinct height has quaternion multiplicity ONE and
unselected inverse can be arbitrarily large. No change to actual
sharp cuts: the rotation is only of a fully occupied positive
source test, never of an observable spectral projector.
Same original canonical paired line source, mandatory kernel, q units.

Take two distinct occupied MATCHED POSITIVE native lines (may have
different true heights c1,c2, or tied). Let E_+ and E_- be their
two-dimensional quaternion subspaces. They are matched under the
actual inverse, so its normalized block S=qK|_(E_-→E_+) is invertible
quaternion-linear between them with singular values s1,s2; S and
S* preserve these selected subspaces (inclusion, matched native
pairing). Other positive lines and kernel all orthogonal to these.
Choose adjoint conventions via the fixed charge identification.
Let A=E_+ H_+ E_+ and B=E_- H_- E_- be positive site-mask contractions
with respective top eigenvalues ≥κ>0. The two localized directions
can be different arbitrary linear combinations WITHIN these selected
two-line spaces, not necessarily matched or actual individual heights.
Let cond(S)≤K (K fixed/polynomial allowed). No norm bound on
unselected inverse, including arbitrarily smaller heights.

## 1. Exact special omission, not approximate diagonalization

Choose top unit vectors a in plus and b in minus with mask
expectations≥κ. On plus space put b'=S b/||S b||. As in packet135
two-dimensional quaternion geometry, choose orthonormal plus
u1,u2 with |<a,u1>|≥1/√2 and |<b',u2>|≥1/√2.
(Quaternion phase aligning overlap of a,b' gives real plane;
choose ±45° on it, arbitrary complement if parallel.)
Then A u1 expectation≥κ/2.

Define MINUS orthonormal basis by
              v2=S* u2 / ||S* u2||,
              v1 any orthonormal complement.
Crucially
               <u2,S v1> = 0 EXACTLY.                    (1)

Not small near a resonance: algebraic choice makes it zero. Also
 |<b,v2>| = |<S b,u2>|/||S*u2||
           ≥ σ_min(S)/(√2 σ_max(S)) = 1/(√2 K),
so B v2 expectation≥κ/(2K²). Since S v1⊥u2 in the selected
two-dimensional plus space, it is proportional to u1; likewise
S*u2 proportional to v2. Their scalar norm product is exactly
s1s2 because the 2×2 quaternion S in these orthonormal bases
is triangular by (1) and its quaternion volume is the product
of its singular values (or eliminate triangular offdiagonal and
compute duplicated complex determinant). Thus

 ||S v1||² ||S*u2||² = s1² s2².                          (2)

This works for bounded condition number even if no exact height
degeneracy. It is NOT a rotation of the actual J or height
operator; only an internal choice of basis in a completely
saturated positive source occupancy.

## 2. Joint site donor with no other-height contamination

Choose a full native paired occupancy U containing both selected
matched positive lines and any other matched positive lines, all
mandatory kernel. Rotate the COMPLETE plus and minus two-line
occupancy bases as above; other occupied lines unchanged.
Omit plus u1 and minus v2, retain exact native u2 and v1.
Use first plus site pair e_+ with mask H_+ and second minus site
pair e_- with mask H_-. All other d−2 unrestricted complete
paired rows canonical native as usual. After cancelling exact
other native paired blocks/mandatory kernel in whole determinant,
the remaining 2×2 quaternion cross matrix is

        [ <e_+, A_full v1>       <e_+, A_full e_-> ]
        [ <u2, S v1>            <u2, A_full e_->  ],

where A_full is true full qK including every unselected native
positive direction. The bottom left is EXACT ZERO by (1).
Hence its quaternion volume is
 |<e_+,S v1>| · |<S*u2,e_->|.
The uncontrolled upper-right covariance is absent from the
determinant, exactly, even if its norm is huge. All other exact
occupied native rows already fix their own slots; mixing of
site rows with those can be eliminated before this residual
block, and it cannot change either cross read with v1,u2 because
they are orthogonal matched cluster. No division by a singular
field-dependent Pfaffian.

Sum positive complete-pair site squared determinants against
H_+,H_- and use (2). With untouched native mass factors this
gives precisely

     M(U) <u1,H_+u1> <v2,H_-v2>
          ≥ (κ²/(4K²)) M(U).                            (3)

All remaining paired rows belong to unrestricted canonical
complete-site sums, invariant under independent quaternion unitary
basis choice on each chirality. This includes rotating across
two different spectral HEIGHTS because those rows carry NO
sharp projector or individual height restriction in the positive
source donor. We are not using a dephased covariance in that
donor; its triangular exact S accounts for the mixed read.
Original positivity then bounds M(U) by C K² κ^-2 times one
common q^d two-site weighted complete-pair source. Supremum of
admissible U also paid by same positive donor, no height count.
For d=4 plus/minus selected cluster occupies all two pairs on
regular stratum; adds compulsory kernel whenever dimension permits.

## 3. Actual distant-core source consequence

Use actual #1592 one-Weyl deterministic local action in each of
two distant cores satisfying its weighted localization hypotheses.
If both core vectors have mask expectation≥κ in the TRUE
two-line occupied plus/minus cluster, and their enlarged deterministic
regions disjoint, packet137 pays the original joint site donor
with energy exponent17/4 and degree4 crude loss. Assume K κ^-1
at most polynomial in depth. Then (3) yields
  [sup selected M(u)] ≤ P_N a^(17/4−4)=P_N a^1/4.
As packet138 use admissible (4,2) whole six-slot splitting,
degree2 unmarked Probe, fixed sum of all true-height row weights
and Cauchy to get a^1/8 absolute B/T/F variation on this class.

This genuinely adds a near-degenerate two-line cluster case:
if both local directions have appreciable mask in the paired
cluster formed by two distinct true adjacent heights, each
quaternion multiplicity1, and their inverse ratio bounded, the
previous same-pair mask domination did NOT need extreme height,
nor τ→0 for a specific native matched line. Exact triangular
rotation eliminates arbitrary unselected covariance. It also
covers one localized plus and minus combination which exist
only after mixing the two true heights, provided matched occupied
cluster has both mask quadratics. For general wider cluster or
tuple not containing an admissible two-line (4,2) selected
envelope, or one sign diffuse/nonlocalized with no second action,
no result. Actual current #1592/137 analytic hypotheses binding.
No global near-resonance occurrence theorem or full D01.2
criterion, no score.
