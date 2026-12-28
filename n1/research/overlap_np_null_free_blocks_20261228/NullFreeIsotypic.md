# Exact null-free hypercubic blocks for the signed lower opposite-handed coefficients

Research only, December 28. This supplements the reviewed local angular-projector and direct local-coefficient cutoff/side notes. It eliminates a particular fixed-reference null-section obstacle for the O,Y outputs, not the full physical reference null problem or any uncomputed original current normalization.

## 1. Exact finite-group character calculation

Let \(H\) be the 192 proper signed coordinate permutations in four Euclidean dimensions, the image of its Spin(4) lift. The even tensor types here descend to H because the central kernel of the spin covering acts trivially when both spins are half-odd-integral. Use for \(R\in H\) the exact integer characters
\[
 v=\operatorname{tr}R,\qquad L=\operatorname{tr}(\Lambda^2_+R),\qquad
 R'=\operatorname{tr}(\Lambda^2_-R).
\]
In terms of fundamental Spin(4) traces \(x,y\), \(v=xy\), \(L=x^2-1\), \(R'=y^2-1\) (exchange the names if desired under opposite orientation). The character of spin \((3/2,1/2)\) is \((x^3-2x)y=(L-1)v\), and the mirror is \((R'-1)v\). The vector character is \(v\).

Enumerate all permutations \(p\) of four axes and signs \(\sigma_i=\pm1\) such that \(\operatorname{sgn}(p)\prod_i\sigma_i=1\). On the six ordered independent two-planes the wedge matrix sends the (i,j) plane to the (p(i),p(j)) plane with sign \(\sigma_i\sigma_j\) times the reversal sign. The two duality-sector traces are
\[
 L=\tfrac12(\operatorname{tr}\Lambda^2R+\operatorname{tr}(*\Lambda^2R)),\quad
 R'=\tfrac12(\operatorname{tr}\Lambda^2R-\operatorname{tr}(*\Lambda^2R)).
\]
All quantities are exact from this signed wedge action. Direct finite character Gram in the order vector, \(YL=(3/2,1/2)\), \(YR=(1/2,3/2)\) is
\[
 \frac1{192}\sum_{h\in H}
 \begin{pmatrix}v\\(L-1)v\\(R'-1)v\end{pmatrix}
 \begin{pmatrix}v&(L-1)v&(R'-1)v\end{pmatrix}
   =\begin{pmatrix}
        1&0&0\\
        0&1&1\\
        0&1&1
      \end{pmatrix}.
\]
This exact integer enumeration was implemented in Python and then the portable checker check_np_charge2_Y_H_character_dec28.js, which prints PASS. It shows that the eight-dimensional restriction of YL is a complex irreducible, YR is an equivalent copy, and both are orthogonal to the irreducible vector character. Crucially one must retain the entire YL/YR multiplicity block; there is no assertion that the finite bare frame distinguishes the two chiral copies.

## 2. Apply the actual charge-two field and null dimensions

Use the original even coordinate space through weight four, with all lower and derivative profile coordinates. The charged scalar bilinears at weight three are even under the exact central coordinate inversion, whereas their first derivatives and charge-two dimension-four same-chirality derivative bilinears are odd. Thus the charge-two weight-four sector used in Algebra blob 5d6e73239bb2937d3225e85794f27910c7446791 §1(1) is exactly the 40-dimensional odd-inversion sector: 32 literal two-spin derivative directions, plus 8 profile directions. Before taking any field equations, for each same chirality the two spin slots and one vector derivative have ordinary free tensor character
\[
 (1/2,0)\otimes(1/2,0)\otimes(1/2,1/2)
   =2(1/2,1/2)\oplus(3/2,1/2),
\]
with the mirror for the other chirality. The two ordered derivative positions reduce to this one independent slot convention by the odd antisymmetry of jet slots at unequal derivative order; their symmetric/antisymmetric spin components are both allowed. The separate total derivative profile entries are still retained; no equation is imposed. The profile derivatives of the two scalar masses add two vector copies. The entire pre-null 40-dimensional character is therefore \(6v+YL+YR\). In the free quotient the exact Algebra Lemma 1(9) gives \(2v+YL+YR\), so its 16-dimensional null plane is precisely four vector representations.

In the actual physical field space the null plane is H-invariant. The exact fixed-reference column and moving-basis maps are H-equivariant (Fields Lemma 2, actual Columns integrated reads, Symmetry and PR955(10),(c)); chirality charge modulo four and central inversion are preserved. The exactly selected moving null subspaces converge to their free null plane with the same dimension, by the original algebra/field-equations and PR955 Older fields Lemma 1, Theorem 2(b). Traces of the finite group action on these invariant finite-dimensional subspaces are unchanged by equivariant transport and continuous under Grassmannian convergence. Hence the actual fixed physical null plane in this sector has the same H character \(4v\), not merely the same dimension. The exact 16-dimensional full isotypic YL/YR block in the original fixed numerical reference therefore has zero intersection with the physical null plane, and its H-isotypic projector kills every null direction in the relevant sector. This includes all possible actual same-block chiral mixing. The physical continuous Spin(4) action on that block is the sum of exactly the two mirror Y representations by Generation through four (22). In particular this full H block is stable under physical continuous rotations; the lower vector/profile nulls cannot be created within it.

For the neutral spin-two O block use the independently reviewed exact H inventory of the earlier T2/E gauge-only source note: both E chiral copies are equivalent, the two T2 copies are inequivalent to the rest, and the whole E_L⊕E_R⊕T2_L⊕T2_R isotypic block is exclusively the curvature-square type. Every neutral spin-derivative or lower/profile representation is orthogonal to these three irreducible H types. The free and hence actual neutral null plane contains none of them, by the same exact equivariant null-character limit. Thus the entire fixed numerical O block is null-free too; the physical continuous rotations preserve that block, and unrestricted mixing inside it must still be retained. The original odd lowest-weight \(7/2\) field space has no null by PR955/Algebra Lemma 1, so K and the physical current have no such quotient ambiguity at their input weight.

For each of the two blocks, its finite H projector is exact in the original fixed reference coordinates, without a numerical physical null projection:
\[
      \Pi_\chi=\frac{\dim\chi}{|H|}\sum_{h\in H}\overline{\chi(h)}\,D_{\rm ref}(h),
\]
using the literally given H action on the complete field/profile coefficient space. Sum the irreducible projectors for the O block. In both cases this kills any null term of a representative and identifies the physical quotient with the whole known raw isotypic block for this particular channel. This is not a construction of the 40/136-dimensional full numerical null plane.

## 3. Consequence for local Ward and angular coefficient computation

The previously reviewed local shell merge/tune method approximates the two physical lower action vectors \(q_+K=uO\), \(\bar q_{\dot\alpha}K=\rho Y\) in the actual fixed-reference quotient, with a controlled physical class error. Apply the exact corresponding H projectors to their local numerical representative. They kill all quotient-null ambiguities and retain the entire intended physical class, by §2. No physical-state-dependent choice of complement or effective approximation of the high-depth FE null vectors is necessary for these two specific outputs. Norm equivalence between the actual quotient and the known finite null-free block gives a bound for the complete projected vector error; quantitative constants can be read from the original finite separating Gram at a sufficiently fine fixed normalized scale, with the actual finite reference lifts restored. They still need their numerical values/effective estimates, not merely an asymptotic free positive sign.

Similarly the local angular-stress coefficient procedure can be performed on each of these full known H blocks. The exact physical angular action preserves their physical images. Applying the same H projector to a representative of each locally computed angular generator output deletes its irrelevant null component and is the identity on its true target class. Thus the numerical angular matrices act in a known finite ordinary coefficient space for O and Y, rather than on an unknown quotient representative. The exact Casimir/highest-weight polynomial projectors previously described then separate the continuous left and right chiral components within these blocks on the same fixed numerical reference. This also works for K on its lowest odd no-null field space. Do not project each raw E/Y chirality alone before this physical angular step.

The source whose angular stress shell is computed must still have the original physical stress reference and current/charge normalization. The preceding exact expression of \(\Theta\) as the symmetric contraction of \(q\bar J+\bar qJ\) can reduce the stress class to lower current transforms, but if its numerical raw representative lies in a neutral sector with nulls one must not assume an arbitrary representative is bounded or discard its complete source corrections. For angular calculation at a fixed scale use the fixed original stress vector as input, or separately control its local physical-quotient approximation before the angular shell. The actual fixed current reference vector and unit, local marked common-support/side hypothesis, local old-tail and fit constants, finite effective integrations and all fixed original scheme normalization choices remain binding. In particular no actual numerical value of the interacting \(\rho/u\), its gauge/fermionic arms, or E12 score is obtained here.

The gain is concrete: the previously isolated requirement of a numerical full FE null plane limit/inverse is not needed to store or compare these particular O,Y lower coefficient and angular matrices. Their entire hypercubic mixing blocks avoid the exact physical null planes by the ordinary exact finite group character and actual original quotient-dimension/equivariance theorem, not by a free-only numerical rank estimate.

## 4. Direct primary check: vector null copies already identified

Re-read the complete exact Algebra blob 5d6e73239bb2937d3225e85794f27910c7446791, §2 Lemma 1. Its lower-bound proof explicitly exhibits four charge-two vector null copies by Lemma 3 of Action blob 407b0cef3ceed85256150d3a01715276e270ec4a, exhausting the null dimension 16. Its concluding representation paragraph explicitly states that (3/2,1/2) and (1/2,3/2) are irreducible and equivalent on the finite group. Thus the original theorem already gives the needed null inventory directly; our exact character enumeration supplies the actual central projector and proves its orthogonality to the vector null block. For the actual Common extension the previously named equivariant transport and same limiting null dimensions remain binding. No inference of an explicit numerical vector null basis or of exact continuous chirality in the bare frame is needed.


## 5. Sparse integer expression for the actual Y projector

The complete character tuple census \((v,Y_L,Y_R):\mathrm{multiplicity}\) is
\[
 (4,8,8):1,\quad (-4,-8,-8):1,\quad
 (2,0,0):12,\quad(-2,0,0):12,\quad
 (1,-1,-1):32,\quad(-1,1,1):32,\quad(0,0,0):102.
\]
The exact enumeration thus verifies \(\langle v,Y\rangle=(32+32-32-32)/192=0\), \(\langle Y,Y\rangle=(64+64+32+32)/192=1\). Let \(C\) denote the central coordinate inversion. On the charge-two odd-inversion sector, \(D_{\rm ref}(C)=-I\) exactly. Therefore the central Y projector can be written especially simply:
\[
 P_Y=\frac{2}{3}I-\frac{1}{24}\sum_{h\in H:\,v(h)=1}D_{\rm ref}(h)
                  +\frac{1}{24}\sum_{h\in H:\,v(h)=-1}D_{\rm ref}(h).
\]
The two 32-element sets are paired by multiplication by \(C\), so the last expression also equals \(2I/3-(1/12)\sum_{h:v(h)=1}D_{\rm ref}(h)\). All matrices here are given by literal finite coordinate rotations and the full profile action. No arbitrary fixed-reference eigenspace search is necessary. This formula does not pick one of the equivalent Y copies; it projects the full multiplicity block. The actual continuous angular projection within that block remains as in §3.

## Independent review (944math, December 28)

ACCEPT exact null-free O/Y block note. Independently replayed the portable JS in isolated tool: 192 elements, Gram [[1,0,0],[0,1,1],[0,1,1]], exact wedge/Hodge signs. Charge2 inversion-odd raw 32 derivative spin +8 scalar profile =6v+YL+YR, null 4v direct original Algebra Lemma1 and exact Common equivariant null transport; entire two-copy 16D Y isotypic null-free, not individual chirality. Neutral O isotypic full both E/T2 copies prior accepted; angular continuous Spin4 spectra act within these known complete blocks, central H projector kills true null terms. Fixed quotient norm equivalence and exact current/stress section + finite source side constants remain binding. No full raw null section or numerical rho/u.

Independent §5 supplement ACCEPT (944math): coefficient d/|H|=8/192=1/24, ±I chars ±8 and inversion-odd D(−I)=−I yield 16/24=2/3, v=±1 pair under −I gives two negative D(h) copies at v=1 →−2/24=−1/12. v=±2,0 Y char0. Census multiplicities sum 192. This is exact whole H isotypic projector, not mirror split.
