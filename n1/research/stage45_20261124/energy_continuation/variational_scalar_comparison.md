# A full compact comparison for the actual one-step variational scalar

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Task and immutable input: [work_packet.md](work_packet.md).
Separate AI review is required.

For one actual normalized side-three step with incoming canonical
positive reference, its global variational scalar has an explicit
two-sided Wilson comparison. The constants are uniform in the
starting free-family depth, volume, compact holonomies and coupling.
The same argument applies to a fixed finite number of steps, with
its displayed dependence on that number.

This does not identify the global minimizer with the local analytic
stationary branch, prove locality of the variational scalar, or
control the complete interacting remainder. No compact field is
removed from the physical integration by introducing a variational
reference.

## 1. Keep the exact normalized kernel

Use the actual eighty-one root/line/root paths \(P(X,\mu,r;U)\)
and their arithmetic average \(M\). For one coarse link
\(\bar U(X,\mu)\), retain the existing real quantities
\[
 a=\sqrt{\det M}\in[0,1],\qquad
 q=\tfrac12\operatorname{Tr}(\bar U^{-1}M)\in[-a,a],\qquad
 t=4/g^2.
 \tag{1}
\]
The average is a real quaternion matrix, so \(M^\dagger M=a^2I\).
The exact Haar denominator is
\[
 Z(t)=\int_{\mathrm{SU}(2)}
          \exp\!\left[\tfrac t2\operatorname{Tr}U\right]\,dU .
 \tag{2}
\]
The original kernel is \(e^{tq}/Z(ta)\). Its value when all paths
equal \(\bar U\) is \(e^t/Z(t)\). Retaining that exact scalar
constant, the full dimensionless potential is
\[
 \boxed{\displaystyle
 V_g(U,\bar U)
 =4(1-q)+g^2\log Z(ta)-g^2\log Z(t).}
 \tag{3}
\]
It satisfies the exact kernel identity
\[
 \frac{e^{tq}}{Z(ta)}
       =\frac{e^t}{Z(t)}\,e^{-V_g(U,\bar U)/g^2}.
 \tag{4}
\]
This formula is continuous also at \(a=0\).

For \(u\ge0\), differentiation under compact Haar measure gives
\[
 0\le\frac{d}{du}\log Z(u)\le1.
 \tag{5}
\]
The upper inequality uses \(\operatorname{Tr}U/2\le1\).
For the lower inequality, pair \(U\) with \(-U\) in the numerator:
the paired integrand is
\((\operatorname{Tr}U/2)\sinh(u\operatorname{Tr}U/2)\ge0\).
Integrating (5) between \(ta\) and \(t\), then using (3), proves
\[
 \boxed{\displaystyle
 4(a-q)\le V_g(U,\bar U)\le4(1-q)\le8.}
 \tag{6}
\]
In particular the complete finite-width normalization correction
to \(4(a-q)\) is nonnegative. No asymptotic replacement of \(Z\)
has been made.

## 2. Compare every averaging path with the straight path

Let \(P_0(X,\mu;U)\) be the three-link straight path from \(3X\)
to \(3X+3\widehat\mu\). The root path to offset \(r\) has word
\(0^{r_0}1^{r_1}2^{r_2}3^{r_3}\), with \(0\le r_\nu\le2\).
Move the three marked \(\mu\)-steps to the front of this word.
Moving past a step in the same direction costs no plaquette;
moving past any other positive step produces one exact transported
plaquette. The number of plaquette occurrences is
\[
 3\sum_{\nu\ne\mu}r_\nu\le18.
 \tag{7}
\]
After the move, the shifted root path cancels its actual inverse.
Thus this is an exact ordered non-Abelian filling of
\(P(X,\mu,r;U)P_0(X,\mu;U)^{-1}\).

Each occurrence contributes its original chord
\(\|I-U_p\|_{\rm op}\), since its conjugating transports are unitary.
Telescoping the complete ordered product and then applying
Cauchy--Schwarz gives
\[
 \|P(X,\mu,r;U)-P_0(X,\mu;U)\|_{\rm op}^2
 \le18\sum_{p\ {\rm in\ its\ filling}}\|I-U_p\|_{\rm op}^2.
 \tag{8}
\]
All repeated occurrences are counted separately.

The exact local incidence is at most 108 occurrences per fine
plaquette, after summing over every \(\mu,r\) and every coarse
root. This finite combinatorial bound is recorded in
[the full certificate](variational_scalar_comparison_certificate.json)
and its
[integer-word replay](verify_variational_scalar_comparison.py).
The replay checks all \(4\cdot81=324\) complete path words.
Their total filling size is 2,916; the largest size is eighteen.
For each elementary face it records its unoriented plane and
the four residues of its lower corner modulo three. The largest
count in this complete residue table is 108.

Here is why that finite table proves a volume-independent
incidence bound. For a fixed relative face occurrence and a fixed
fine face on a periodic lattice, there is at most one coarse
root producing it, and there is exactly one when their four
residues agree. This follows from the bijection between coarse
roots and fine sites in a fixed residue class. At a small
periodic quotient, different occurrences that coincide are still
different entries in the table. Winding transports remain in
the exact word identity.

Convexity of the squared operator norm, (8), and this incidence
bound now give
\[
 \begin{split}
 \sum_{X,\mu}\|M-P_0\|_{\rm op}^2
 &\le\frac1{81}\sum_{X,\mu,r}\|P(X,\mu,r;U)-P_0\|_{\rm op}^2\\
 &\le\frac{18\cdot108}{81}
                      \sum_p\|I-U_p\|_{\rm op}^2\\
 &=12S_W(U).
 \end{split}
 \tag{9}
\]

## 3. The kernel cost controls the actual coarse-link mismatch

The real quaternion identity in (1) gives, on every compact field,
\[
 \|\bar U-M\|_{\rm op}^2
        =1+a^2-2q=(1-a)^2+2(a-q).
 \tag{10}
\]
The reverse triangle inequality gives
\((1-a)^2\le\|P_0-M\|_{\rm op}^2\).
Combining both facts with the squared triangle inequality,
\[
 \|\bar U-P_0\|_{\rm op}^2
 \le4\|P_0-M\|_{\rm op}^2+4(a-q).
 \tag{11}
\]
This also holds at \(a=0\); no polar inverse has been used.
Equations (6), (9), and (11) imply
\[
 \boxed{\displaystyle
 \sum_{X,\mu}\|\bar U-P_0\|_{\rm op}^2
       \le48S_W(U)+\sum_{X,\mu}V_g(U,\bar U).}
 \tag{12}
\]

A coarse plaquette differs from its four straight fine edges
by the four full link mismatches in (12). The straight boundary
is a three-by-three fine plaquette panel. Its exact ordered
filling has nine plaquettes. Telescoping, followed by the
thirteen-term squared-sum inequality, gives
\[
 \|I-\bar U_p\|_{\rm op}^2
 \le13\left(
       \sum_{e\in\partial p}\|\bar U_e-P_{0,e}\|_{\rm op}^2
       +\sum_{f\in{\rm panel}(p)}\|I-U_f\|_{\rm op}^2\right).
 \tag{13}
\]
Every coarse link has six plaquette incidences. The panels,
translated by coarse roots, use each fine plaquette at most
once. The replay checks all six complete panel words and their
residue incidence, which is exactly one on the used faces.
The same residue argument as above includes all periodic seams.
Multiplying (13) by two and summing yields
\[
 \begin{split}
 S_W(\bar U)
 &\le156\sum_{X,\mu}\|\bar U-P_0\|_{\rm op}^2+13S_W(U)\\
 &\le7501S_W(U)+156\sum_{X,\mu}V_g(U,\bar U).
 \end{split}
 \tag{14}
\]
The integer is \(156\cdot48+13=7501\).

## 4. The actual variational comparison

Use the complete positive reference already proved in
[the Wilson comparison](../compact/positive_reference_wilson_comparison.md),
with its unchanged \(0<c<1\) and \(M_{\rm gauge}\):
\[
 cS_W(U)\le S_j^+(U)
            \le(c+M_{\rm gauge}^2+1)S_W(U).
 \tag{15}
\]
The full scalar potential for the normalized step is
\[
 \mathcal S_j(U;\bar U)
       =S_j^+(U)+\sum_{X,\mu}V_g(U,\bar U).
 \tag{16}
\]
Its minimum over the entire compact fine configuration space
exists by continuity and compactness. There is no choice of
small-field sector in that minimum.

Since \(c<1\) and \(156<7501\), (14)--(16) give the lower bound
\[
 \mathcal S_j(U;\bar U)
                  \ge\frac{c}{7501}S_W(\bar U).
 \tag{17}
\]
For the upper bound use the exact local staircase refinement
\(E(\bar U)\) of
[the complete reconstruction](../../stage35_followup_20261124/compact/staircase_reconstruction.md).
Its eighty-one paths all equal the prescribed coarse link;
therefore \(a=q=1\) and \(V_g=0\) in every kernel, including
its full denominator. Its Wilson action is exactly
\(S_W(E(\bar U))=9S_W(\bar U)\). Thus
\[
 \boxed{\displaystyle
 \frac{c}{7501}S_W(\bar U)
 \le\min_U\mathcal S_j(U;\bar U)
 \le9(c+M_{\rm gauge}^2+1)S_W(\bar U).}
 \tag{18}
\]
This is an actual global variational bound for the stated
one-step input. It holds for every compact coarse field,
every starting free-family depth and every \(g>0\).

For exactly \(k\) steps with the same coupling, the full
variational history starting from this \(S_j^+\) consequently
has lower coefficient \(c/7501^k\) and upper coefficient
\(9^k(c+M_{\rm gauge}^2+1)\) in (18). All intermediate
fields are varied and all kernels retained. The lower
statement follows by successive applications of (14); the
upper statement uses the repeated exact staircase, whose
every kernel cost is zero. These constants are uniform in
the starting depth for each fixed \(k\). They are not
uniform as \(k\) tends to infinity.

If a common multiplier \(g_0^{-2}\) is factored from a history
whose individual normalized kernels have widths \(g_i\),
replace the lower numerator \(c\) by
\[
 \min\{c,g_0^2/g_1^2,\ldots,g_0^2/g_k^2\}.
 \tag{19}
\]
The upper bound is unchanged, because every staircase kernel
still vanishes exactly. Uniformity then needs the actual
positive lower bound on these ratios.

## 5. A signed terminal-reference application and its exact limit

The full function \(\bar U\mapsto\min_U\mathcal S_j(U;\bar U)\)
is a continuous gauge-invariant scalar reference. Equation
(18) proves the global hypotheses of the already accepted
terminal normalizer with
\[
 c_{\rm gauge}=c/7501,\qquad
 C_{\rm gauge}=9(c+M_{\rm gauge}^2+1).
 \tag{20}
\]
Keep the full repeated covariant Majorana family at the
terminal lattice and the original terminal mass interval.
The theorem's explicit constants, using (20), then give its
signed reference normalization and the complete
[curvature-energy source bound](terminal_curvature_energy.md).
This application is uniform in the starting free-family depth.
If (16) carries the physical width \(g\), it is held fixed
when the theorem performs its auxiliary Boltzmann comparison;
the constants (20) work uniformly for all those choices.

This reference application does not identify that Gaussian
reference with the complete physical output. The latter
retains the exact normalized prefactor
\[
 \left[\frac{e^{4/g^2}}{Z(4/g^2)}\right]^{4V_c}
 \tag{21}
\]
and, after factoring \(\exp[-\min_U\mathcal S_j/g^2]\),
the full fine integral with scalar factor
\[
 \exp\!\left[
 -\frac{\mathcal S_j(U;\bar U)
             -\min_{U'}\mathcal S_j(U';\bar U)}{g^2}\right].
 \tag{22}
\]
Every original Majorana kernel, input interaction, source,
contact and gauge orbit remains inside that integral.
Equation (22) is at most one in its scalar absolute value;
it supplies no bound on the full normalized interacting
remainder or on its connected coefficient supports.

In particular, the global minimum in (18) has not been
proved to equal the local complex stationary branch
\(U_{*,j}\) used in the analytic component theorem.
Nor has the variational function been given the complete
local positive-atom decomposition required for repetition.
Replacing \(S_j^+\) by this generated reference at every
later step would require uniform estimates beyond the
fixed-\(k\) statement. The explicit factor \(9^k\) cannot
be hidden in a starting-depth-independent constant when
that number of steps itself grows.

## 6. Verification

The executed exact program checks 330 noncommuting free-group
identities, the complete path-filling residue table, and the
rational constants in (9)--(18). It checks all local labels;
the proof above explains their translation to arbitrary
volume. Its certificate does not prove an analytic stationary
map, an infinite-history bound, interacting source matching,
or a milestone completion.
