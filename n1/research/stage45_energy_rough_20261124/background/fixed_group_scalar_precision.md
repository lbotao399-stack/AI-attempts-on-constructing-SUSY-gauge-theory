# Exact compact cuts and scalar precision for a fixed group of steps

24 November 2026, America/Los_Angeles. Human operator: Li Botao. Author:
ChatGPT, GPT-6 Astra Pro, background/locality agent. Task
stage45-energy-rough-20261124,
[Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
under parent Issue 72. Exact scientific input:
8316bf4e302d1e3c734f433907e174c983628666.

This proves a local positive decomposition of the actual coupled scalar
reference for a fixed number \(k\ge1\) of original steps, with
\(L=3^k\). It gives a complete compact cut inequality on every terminal
background and a complete Hessian gap after every specified cut at a
flat terminal background. The constants are uniform in starting depth
and volume; their dependence on \(k\) is explicit. The whole starting
reference, all intermediate fields, all 81 paths per kernel and every
normalization remain. The curved stationary and coefficient-composition
conditions of C15 are not inferred from the flat Hessian bound.

The source inputs are the actual
[averaged compact kernel](../../stage35_followup_20261124/gauge/averaged_compact_block.md),
[normalized compact coercivity](../../stage40_20261124/compact/averaged_compact_coercivity.md),
its [local positive decomposition](../../stage40_20261124/compact/positive_cut_decomposition.md),
and the
[positive all-depth reference](../../stage40_connected_20261124/compact/positive_reference_localization.md).
All source constants below retain those normalizations.

## 1. The physical history and the exact scalar normalization

Let the starting reference be \(S_j^+(U_0)\). Keep the actual compact
history \(U_0,\ldots,U_k\), with \(U_k\) fixed in the conditional
integral. Perform the existing exact nested forest change of variables.
Every internal forest link at every history level is identity in this
chart; the original gauge-orbit variables retain their normalized Haar
integrals. In particular an intermediate link is not set to its
stationary value. Each current three-cell has 244 nonforest links,
and every such link retains all three Pauli coordinates.

For a link at history level \(i+1\), use precisely the source matrix
average \(M\), its quaternion norm \(t=\sqrt{\det M}\), and
\(q=\operatorname{Tr}(U_{i+1}^{-1}M)/2\). The relative kernel potential is
\[
 V_{g_i}(U_{i+1},U_i)
 =4(1-q)+g_i^2\left[
      \log Z(4t/g_i^2)-\log Z(4/g_i^2)\right],
 \qquad
 Z(h)=\int_{SU(2)}e^{h\operatorname{Tr}V/2}\,dV .
 \tag{1}
\]
The integral in (1) has unit-mass Haar measure. It is the actual
field-dependent denominator, including \(M=0\). The source proves
\[
 4(t-q)\le V_{g_i}\le4(1-q),\qquad V_{g_i}\ge0
 \quad(g_i>0).
 \tag{2}
\]

Write \(\sum_a V_{g_i,a}\) for the sum over all actual links at level
\(i+1\). If \(g_0\) is also the starting reference coupling, the
literal scalar factor in the full density is
\[
\begin{split}
 e^{-S_j^+(U_0)/g_0^2}
 \prod_{i=0}^{k-1}\prod_a K_{3,1,g_i}(U_{i+1,a}\mid U_i)
 ={}&
 \prod_{i=0}^{k-1}
 \left[\frac{e^{4/g_i^2}}{Z(4/g_i^2)}\right]^{4V_{i+1}}\\
 &\times
 \exp\!\left[-\frac{S_j^+(U_0)}{g_0^2}
             -\sum_{i=0}^{k-1}\frac{\sum_a V_{g_i,a}}{g_i^2}\right].
\end{split}
\tag{3}
\]
Here \(V_{i+1}\) is the number of sites at that history level, as in
the source kernel normalization. The scalar factors in the first line
are retained exactly. The complete incoming interaction, the full
Majorana polynomial, every external source and the exact opposite
Majorana stabilizer multiply both sides unchanged.

For unequal actual couplings, let \(g_{\max}\) and \(g_{\min}\) be
their maximum and minimum, including the starting coupling. In the
dimensionless action obtained by multiplying the exponent in (3) by
\(g_{\max}^2\), all the coefficients of \(S_j^+\) and \(V_{g_i}\)
are at least one. Their excess coefficients remain nonnegative local
terms. No comparison of consecutive running couplings is assumed.
In units of the starting \(g_0^{-2}\), the lower gap proved below
must instead be multiplied by \(g_0^2/g_{\max}^2\).

The exact starting positive reference supplies
\[
 S_j^+(U_0)=\gamma S_W(U_0)
                  +\text{its complete nonnegative remaining atoms},
 \quad
 \gamma=\frac c2,\qquad c=\frac{(2/\pi)^{12}}{722}.
 \tag{4}
\]
The same reserve survives the existing finite positive localization.
If that finite reference is used, its entire omitted tail stays with
its original minus sign in the complete interaction, exactly as in
equation (20) of the source localization theorem. It is not discarded.

## 2. Actual compact transfer of one coarse Wilson action

At one original step retain the source's thin root transport \(T_a=P_{a,0}\).
It is an integrated link, used only in the following identities.
Keep the source notation
\[
 s_p=\|1-U_p\|^2,\qquad
 t_a^2=\|T_a-U'_a\|^2,\qquad
 d_{ar}^2=\|P_{a,r}-T_a\|^2 .
 \tag{5}
\]
All norms here are fundamental operator norms. Equations (8)--(10)
of the normalized compact coercivity proof give
\[
 t_a^2\le\frac4{81}\sum_r d_{ar}^2+V_{g,a},\qquad
 \sum_{a,r}\ell_{ar}m_{ar,p}\le1134,\qquad
 d_{ar}^2\le\ell_{ar}\sum_p m_{ar,p}s_p.
 \tag{6}
\]
Consequently, with \(S_W(U)=2\sum_p s_p\),
\[
 \sum_a t_a^2\le56\sum_p s_p+\sum_aV_{g,a}
                    =28S_W(U)+\sum_aV_{g,a}.
 \tag{7}
\]
The potential in (6)--(7) is (1), not an unnormalized chord action.

For a coarse plaquette, the word \(T_p\) is its actual side-three
fine rectangular loop. Fill it by the nine elementary plaquettes
in that plane, keeping the complete parallel transports of every
factor. The exact product orders the transverse rows as \(0,1,2\)
and, inside each row, the horizontal plaquettes as \(2,1,0\).
Conjugate each plaquette by the path first up the left boundary
to its row and then across that row to its starting corner.
Adjacent cancellation first gives each row boundary and then
the complete side-three boundary. This is the noncommuting word
identity with nine factors. Telescoping unitary factors and
Cauchy--Schwarz give
\[
 \|1-T_p\|^2\le9\sum_{\text{its nine fine faces}}s_f.
 \tag{8}
\]
For each orientation these aligned tiles are disjoint in their
two active coordinates; their two other coordinates are fixed
root coordinates. Thus each fine plaquette belongs to at most one
tile in the sum over coarse plaquettes of that orientation.
This statement counts cover occurrences before periodic
identification. On periods one or two, repeated links and inverse
occurrences are still counted; no winding face is removed.
It follows that
\[
 \sum_p\|1-T_p\|^2\le9\sum_f s_f=\frac92 S_W(U).
 \tag{9}
\]

For a coarse plaquette with its four edge occurrences,
\[
 \|1-U'_p\|^2
 \le2\|1-T_p\|^2+8\sum_{a\in\partial p}t_a^2.
 \tag{10}
\]
Each coarse oriented edge has six plaquette occurrences, also on
a small periodic quotient when multiplicities are retained.
Multiplication by the Wilson factor two and summation prove
\[
\begin{split}
 S_W(U')
 &\le4\sum_p\|1-T_p\|^2+96\sum_a t_a^2\\
 &\le2706\,S_W(U)+96\sum_aV_{g,a}.
\end{split}
\tag{11}
\]
The integer is exact: \(4(9/2)+96\cdot28=2706\).

The difference in (11) has a local nonnegative atom decomposition.
To give the complete identity, let the tile multiplicity of a fine
plaquette mean its number of occurrences in the tiles in (8).
It is either zero or one on the cover. The identity is
\[
\begin{aligned}
&2706S_W(U)+96\sum_aV_{g,a}-S_W(U')\\
&=2\sum_p\left[2\|1-T_p\|^2
       +8\sum_{a\in\partial p}t_a^2-\|1-U'_p\|^2\right]\\
&\quad+4\sum_p\left[9\sum_{\text{tile}(p)}s_f-\|1-T_p\|^2\right]\\
&\quad+96\sum_a\left[\frac4{81}\sum_r d_{ar}^2+V_{g,a}-t_a^2\right]\\
&\quad+\frac{384}{81}\sum_{a,r}
          \left[\ell_{ar}\sum_f m_{ar,f}s_f-d_{ar}^2\right]\\
&\quad+\sum_f\left[
5412-36\,\text{tile multiplicity}(f)
       -\frac{384}{81}\sum_{a,r}\ell_{ar}m_{ar,f}
                   \right]s_f .
\end{aligned}
\tag{12}
\]
Every bracket is nonnegative by (6), (8) or (10). The last
coefficient is nonnegative since
\[
 36+\frac{384}{81}\,1134=5412.
 \tag{13}
\]
Expansion cancels every thin plaquette, \(t_a^2\), and \(d_{ar}^2\).
The remaining fine plaquette coefficient is exactly 5412, which
equals the coefficient of \(s_f\) on the left of (12).
This is a decomposition on actual noncommuting compact links,
with all original supports and factor multiplicities.

## 3. Exact distribution through the complete history

Each sum \(\sum_aV_{g_i,a}\) below means the entire original
level-\(i\) normalized potential. The following equality is
an exact telescoping of full actions:
\[
\begin{split}
 \gamma S_W(U_0)+\sum_{i=0}^{k-1}\sum_aV_{g_i,a}
={}&\frac{\gamma}{5412^k}S_W(U_k)\\
&+\sum_{i=0}^{k-1}\frac{\gamma}{2\,5412^i}
                      \left[S_W(U_i)+\sum_aV_{g_i,a}\right]\\
&+\sum_{i=0}^{k-1}
  \left[1-\frac{\gamma}{2\,5412^i}
           -\frac{96\gamma}{5412^{i+1}}\right]\sum_aV_{g_i,a}\\
&+\sum_{i=0}^{k-1}\frac{\gamma}{5412^{i+1}}
  \left[2706S_W(U_i)+96\sum_aV_{g_i,a}-S_W(U_{i+1})\right].
\end{split}
\tag{14}
\]
Every coefficient is nonnegative. In particular the third-line
coefficient is at least
\[
 1-\frac12-\frac{96}{5412}=\frac{435}{902}>0,
 \tag{15}
\]
because \(0<\gamma<1\).

Expand every last-line bracket by (12). Expand each second-line
action by equation (5) of the source positive cut decomposition.
That exact identity, valid at an arbitrary fixed or variable
coarse field, retains the relative on-site terms
\[
 \sum_{i=0}^{k-1}
     \frac{\gamma}{3408\,5412^i}
     \sum_{e\ {\rm nonforest\ at\ level}\ i}
          \|U_{i,e}-E(U_{i+1})_e\|^2.
 \tag{16}
\]
All its other brackets remain with their actual coefficients and
supports. The variables \(U_{i+1}\) in those supports are
integrated history variables when \(i+1<k\), not external
parameters. Formula (16) is still a coupled history expression;
it is not yet the absolute on-site reserve used for cuts.

## 4. Local extraction of absolute on-site confinement

Use the coherent staircase from the fixed terminal field:
the level-\(i\) reference is \(E_{k-i}(U_k)\), obtained by
composing the actual staircases \(k-i\) times. It is identity
on every internal edge and repeats the terminal link on a
terminal-cell boundary. No chosen group-valued average occurs.

For an actual nonforest link at level \(i\), follow its parent
edge only while the current edge is a boundary edge. Stop when
the reference is identity on an internal edge, when the parent
is a fixed forest edge, or when the terminal edge is reached.
The resulting ancestry chain has at most \(k-i\) relative
differences from (16). In the retained nested root frames their
matrix telescoping is exactly
\[
 U_{i,e}-E_{k-i}(U_k)_e
  =\sum_{(j,a)\ {\rm in\ its\ chain}}
                \left[U_{j,a}-E(U_{j+1})_a\right].
 \tag{17}
\]
There is no logarithm identity in (17). It is addition of actual
matrix differences with identical intermediate endpoints.
The fixed forest parent, when encountered, is identity in both
terms. Thus the following is one nonnegative local atom for each
starting link:
\[
 k\sum_{(j,a)\ {\rm in\ its\ chain}}
             \|U_{j,a}-E(U_{j+1})_a\|^2
                  -\|U_{i,e}-E_{k-i}(U_k)_e\|^2\ge0.
 \tag{18}
\]

Each parent edge has exactly 27 boundary children before possible
termination at a forest edge. A fixed relative difference at
level \(j\) therefore belongs to at most
\[
 \sum_{r=0}^{j}27^r\le k\,27^{k-1}
 \tag{19}
\]
of the chains starting at any history level. Cover occurrences,
including coincident edges on a small torus, remain separate
in this count.

Define the following explicit lower Hessian constant:
\[
 h_L=
 \frac{\gamma}{6816\,k^2\,146124^{\,k-1}}
 =\frac{(2/\pi)^{12}}
        {9842304\,k^2\,146124^{\,k-1}},
 \qquad 146124=5412\cdot27 .
 \tag{20}
\]
The complete identity converting (16) is obtained by retaining
\[
 2h_L\sum_{i,e}\|U_{i,e}-E_{k-i}(U_k)_e\|^2,
 \tag{21}
\]
adding \(2h_L\) times every bracket (18), and retaining, for
each relative difference at level \(j\), the exact leftover
coefficient
\[
 \frac{\gamma}{3408\,5412^j}
       -2h_L k\,
       \#\{\text{ancestry chains containing that difference}\}.
 \tag{22}
\]
It is nonnegative by (19)--(20). Expansion cancels (21) against
the negative terms of (18), and the chain multiplicities against
(22), leaving exactly (16). This supplies individual positive
atoms for the cut theorem; it does not infer arbitrary-cut
stability from a summed inequality.

Every ancestry atom retains its full chain of history variables
and terminal links. In starting-lattice coordinates its
diameter is bounded in terms of \(L\). The new atoms in
(12), (14), (18) and (22) meet only a fixed number of adjacent
terminal \(L\)-cells. Initial reference atoms retain their
original complete paths, including all windings and the
declared finite-localization range.

## 5. Complete compact cuts and their flat Hessians

Combine (4), (12), (14), and (18)--(22), and retain the positive
excess coupling-weight terms from section 1. This is an exact
positive decomposition of the dimensionless scalar action in
(3), with the reserve (21). It is valid on the entire real
compact history and for every terminal field.

For any union \(D\) of terminal \(L\)-cells, keep every term
(21) on its complement, and keep precisely the other complete
positive atoms whose original integration-variable supports lie
there. The comparison inequality retains on \(D\) the full
reserve (21). Equivalently one may multiply any of the other
positive atoms by any number in \([0,1]\). The original
compact integrations, their Haar normalization, the terminal
term in (14), and all deleted physical terms remain in the
exact cut insertion. None is discarded from the density.

For the Hessian assertion assume the terminal plaquettes are
identity. Terminal holonomies and root frames are arbitrary.
The coherent history is then flat, each potential (1) is zero
there, and every positive atom above has zero value and
gradient. Hence every one of its complete real Hessians is
positive semidefinite. In local coordinates
\[
 U_{i,e}=E_{k-i}(U_k)_e\exp(iu_{i,e}^a\sigma^a/2),
 \tag{23}
\]
the Hessian of the corresponding term (21) is exactly
\(h_L I\), because
\(\|1-\exp(iu^a\sigma^a/2)\|^2=2[1-\cos(|u|/2)]\).
All three coordinates at every retained edge are included.
Consequently both the full matrix and every specified cut
matrix satisfy
\[
                         H_{\rm history}^{\rm cut}\ge h_L I .
 \tag{24}
\]

There is an explicit upper bound as well. The starting flat
Hessian is the complete repeated \(H_j\), or its finite
positive localization, and
\[
             H_j\le (2/\pi)^{-12}\operatorname{curl}^{\dagger}
                                      \operatorname{curl}
                 \le16(2/\pi)^{-12}I .
 \tag{25}
\]
This is the full-field comparison in equation (4) of
[averaged_free_locality.md](../../stage35_followup_20261124/gauge/averaged_free_locality.md).
It includes flat holonomies.

For one kernel, the upper bound (2), differentiated at its
zero minimum, bounds its complete Hessian quadratic form by
the average of
\(\lvert A_{i+1,a}-\sum_{\text{three path edges}}A_{i,e}\rvert^2\).
Unitary adjoint transports are kept in a nontrivial flat frame.
Each fine oriented edge has exactly three occurrences among
all 81 straight paths per coarse edge, summed over coarse
anchors. Cauchy--Schwarz therefore bounds that average by
\[
              2\|A_{i+1}\|^2+\frac29\|A_i\|^2 .
 \tag{26}
\]
Here \(A_k=0\) in the conditional Hessian. Summing (26) over
the complete history gives at most \(20/9\) times its full
squared norm. Removing positive Hessian atoms cannot increase
this bound. Thus, in the same \(g_{\max}^{-2}\) normalization,
\[
 h_LI\le H_{\rm history}^{\rm cut}
             \le H_{\rm history}
             \le B_LI,\qquad
 B_L=\frac{g_{\max}^2}{g_{\min}^2}
                \left[16(2/\pi)^{-12}+\frac{20}{9}\right].
 \tag{27}
\]
For a cut matrix on fewer coordinates, its comparison with
the full matrix means its block extension by \(h_LI\) on
the removed coordinates. All intermediate gauge variables
are present in that extension.

The physical, unrescaled Hessian has gap \(h_L/g_{\max}^2\).
For common kernel and starting coupling, \(B_L\) has no
coupling ratio and (24) is uniform in starting depth and
volume for every positive coupling. For unequal widths,
their displayed ratio is retained, not assumed bounded.

## 6. Actual support ranks and positive Gaussian forest cuts

For a bounded collar statement, use the actual finite positive
localization of the starting reference and retain its entire
opposite tail in the interaction as in section 1. For the
unsplit reference the gap still holds, but its atoms have
unbounded support and no bounded-collar conclusion is inferred.

One terminal \(L\)-cell contains exactly
\[
 \frac{732(81^k-1)}{80}
 \tag{28}
\]
real nonforest integration coordinates over all history
levels. This follows by summing
\(732\sum_{i=0}^{k-1}81^i\), not by reusing the one-step
dimension 732.

For a prescribed cut, let \(J\) be the union of terminal
\(L\)-cells covering the original positive-atom footprints
deleted by that cut, including the removed on-site blocks.
Thus \(|J|\) counts terminal \(L\)-cells, not individual
history variables or subsequently attached source supports.
Then the positive
matrix difference between the full precision and its good
cut block plus \(h_LI\) on \(D\) has rank at most
\[
                  \frac{732(81^k-1)}{80}\,|J|.
 \tag{29}
\]
The footprint in (29) is fixed before any covariance,
Majorana or source expansion. Attaching those later supports
does not enlarge this strong rank. For the initial localized
reference, use its actual finite collar; its exactly retained
long tail is treated as in the source localization identity.

For completeness the flat forest moment follows with explicit
constants. Let \(V\) be the sum of removed positive Hessian
atoms and retain the on-site blocks, so that
\[
                 0\le V,\qquad H-V\ge h_LI,\qquad H\le B_LI .
 \tag{30}
\]
Take the forest vertices to be the connected overlap
components of these original removed-atom supports, together
with blocks for the remaining coordinates. This groups only
actual positive-cut supports, before any other expansion.
The components are disjoint, and \(V\) is block diagonal on
this partition. Every atom removed by a component is wholly
inside that component; it is not assigned to several
independent forest vertices.

Set \(p=1+h_L/(2B_L)\). Then
\[
                    H-pV\ge h_LI/2 .
 \tag{31}
\]
For \(C=H^{-1}\), let \(C_T\) denote the actual positive
forest block multiplication from
[positive_cut_gaussian_stability.md](../../stage40_connected_20261124/curved/positive_cut_gaussian_stability.md).
Since \(pV+h_LI/2\) is block diagonal on this same partition,
positivity of that block multiplication sends
\[
 C\le(pV+h_LI/2)^{-1}
 \quad\hbox{to}\quad
 C_T\le(pV+h_LI/2)^{-1}.
 \tag{32}
\]
Inversion gives the complete tilted precision bound
\[
                 C_T^{-1}-pV\ge h_LI/2 .
 \tag{33}
\]
Also \(C_T\ge B_L^{-1}I\). Keeping all eigenvalues and
cancelling only the exact unit eigenvalues outside the
rank of \(V\), the full Gaussian moment is therefore
\[
 \mathbb E_{C_T}
       \exp\!\left(\frac p2\phi^TV\phi\right)
 =\det(I-pC_T^{1/2}VC_T^{1/2})^{-1/2}
 \le\left(\frac{2B_L}{h_L}\right)^{\operatorname{rank}V/2}.
 \tag{34}
\]
Equations (29) and (34) pay the original removed scalar
support only. They do not make a rough physical compact
insertion small, and do not count its source degree as
additional positive-cut rank.

## 7. Scope of the fixed-group result

The global action identity and compact cuts are valid at an
arbitrary terminal compact field. The Hessian and Gaussian
claims (24)--(34) require a flat terminal field. At a curved
coherent staircase, the positive atoms can have nonzero
values and gradients. Their nonnegativity then does not
imply positive Hessians after subtracting their constants
and linear terms. A whole-history relative comparison and
its full compensation are still required there, followed
by the actual stationary-map and coefficient-support bounds.
The one-step curved theorem does not supply them for the
new history atoms.

The gap in (20) tends to zero when \(k\) increases. This is
consistent with the exact counterexample in
[retained_history_reference_scope.md](../../stage45_20261124/compact/retained_history_reference_scope.md).
The present result holds for each fixed chosen grouping,
uniformly in the starting depth; it is not a gap uniform
in the entire accumulated history depth.

The result closes the previously missing fixed-group,
flat-terminal scalar positive-cut precision estimate.
It does not identify a generated scalar output with
\(S_{j+k}^+\), prove the full curved mixed theorem, alter
the complete source radius, or establish C15 or C16.
The actual scalar compensation and physical normalization
remain in the complete density with their original signs.
No milestone status or score change is claimed.
