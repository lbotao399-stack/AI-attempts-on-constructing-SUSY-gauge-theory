# Euler scalar FE: exact bidegree transport and single-kernel remainder

Signed /root/np_coefficient_rg, Dec28. Primary Rectangular99ccc444c8cc938df7160bc6f07061d8c77ef898 (1)–(8), FE674823e519b703f01a1f50f78ac91f3258a65b38, Columns0af3494e8e99bbc22130965f8848da43fbe0af50 §§1–3 and companion literal scalar FE finite decomposition. A new exact all-rank source identity, distinct from a numerical evaluation of the final mass contact.

## 1. Separate chiral degree, not just total degree

Write a homogeneous fine wedge as bidegree (r_+,r_-) relative to the **fixed raw chiral subspaces** F_+ and F_-. In the augmented exterior pairing (Rectangular(1),(2)), fine plus entries are in F_+, fine minus entries in G_-. Likewise coarse test plus entries are in F_+, test minus in G_-. Consequently the only possible output bidegree is
\[
 r'_+=r_+-\dim F_++\dim G_+,\qquad r'_-=r_- .
\]
This holds for every input wedge, all singular compressions and every actual spin-blind S. It is independent of the occupied reference P,H. It yields TWO intertwiners:
\[
 Q_F=\dim F_+-n_+-n_-,\qquad {\cal E}_F=\dim F_+-n_++n_-,
 \qquad
 \mathcal C_S Q_F=Q_G\mathcal C_S,\quad
 \mathcal C_S{\cal E}_F={\cal E}_G\mathcal C_S .
\]
The first counts signed integer charge; the second has commutator -X_i with BOTH raw centered X_+ (creation) and X_- (removal), while the adjoints have commutator +X_i^\dagger. Therefore the latter counts slot number rather than signed chirality. Actual gauge averaging, spin-blind paths and repeated retained transfer preserve these identities as linear exterior operators. It does NOT mean the interacting occupied reference has fixed separate chiral degrees.

For site-diagonal profiles f_F,f_G, let \({\cal E}_F(f)=\operatorname{Tr}_{F_+} f-d\Gamma(\Gamma f)\). Exact weighted transport reads
\[
 \mathcal C_S e^{\epsilon {\cal E}_F(f_F)}
 =e^{\epsilon{\cal E}_G(f_G)}\mathcal C_{S_\epsilon,S_\epsilon},
 \qquad S_\epsilon=e^{-\epsilon f_G} S e^{\epsilon f_F}.
\]
The two substitutions receive the **same** exponent, unlike the signed charge degree (opposite exponent). To check it use the augmented-space diagonal map
\(H=e^{-\epsilon f_F}|_{F_+}\oplus e^{+\epsilon f_G}|_{G_-}\) and coarse ordinary map \(E=e^{-\epsilon f_G}|_{G_+}\oplus e^{+\epsilon f_G}|_{G_-}\). Direct multiplication gives \(A_F(S)e^{-\epsilon\Gamma f_F}=H A_F(S_\epsilon)\), \(A_G(S)=HA_G(S_\epsilon)E^{-1}\). The ratio \(\det H/\det E=e^{-\epsilon\operatorname{Tr}_{F_+} f_F+\epsilon\operatorname{Tr}_{G_+} f_G}\) cancels the two degree scalar prefactors by exterior pairing. Differentiate at zero: both substitution variations have literal path endpoint factor \(f_F(u)-f_G(v)\). They vanish term by term on the constant profile, independently of long-support cutoff. This extends to a composition and records each path derivative separately; no gauge or wave refit.

## 2. Exact single-kernel Euler FE difference

The literal neutral raw Euler row is \(R_E=R_+^{[0]}+R_-^{[0]}\). At constant profile its actual occupied formula is
\[
 (2h_N^{-2})^{-1}R_E\Psi_\Pi
 =\big(\operatorname{Tr}(1-\Pi_{++})+
       d\Gamma(-P_++P_+\Pi P_++P_-\Pi P_-)\big)\Psi_\Pi.
\]
Put \(\Pi_d=P_+\Pi P_++P_-\Pi P_-\). Then exactly
\[
 \boxed{(2h_N^{-2})^{-1}R_E\Psi_\Pi
 =\big[{\cal E}_F-\operatorname{Tr}\Pi_{++}
             +d\Gamma(\Pi_d-P_-)\big]\Psi_\Pi.}
\]
There is no projection product in this identity: \(\Pi_d-P_-=\Gamma D_d\), where \(D_d=(D+\Gamma D\Gamma)/2\); \(\Pi_{++}=D_{++}\). Thus the difference uses the **same single Wilson-sign kernel entries**, with their original support tags, and the exact slot-local identity. Do not replace \(D_d\) by \(D^\dagger D\) in a numerical cutoff test; this introduces an intermediate path and changes the read-support bookkeeping. The latter equality is useful only for symbolic soft-order analysis, by overlap normality and GW.

At nonconstant f the same decomposition holds with scalar \(-\operatorname{Tr} f\Pi_{++}\) and generator
\[
 -P_+ f(1-\Pi)P_+ +P_-\Pi fP_-+\Gamma f
 = f(\Pi_d-P_-)+P_-[\Pi,f]P_-.
\]
The last term is an explicit derivative profile on a single original kernel. This formula does not combine different long supports through \(\Pi^2\).

On each nontrivial canonical matched pair \(w=(c,s)\) with complement \((-s,c)\), the reference Euler tangent from \(-\Gamma\) is \(2cs\); the remainder tangent is \(-2c^3s\). Its scalar, after taking the occupied trace and subtracting \(\Pi_{++}\), is \(-2c^2s^2\). They sum to the previously verified raw Euler tangent \(2cs^3\). On the flat massless principal branch \(c=O(|p|),s=1+O(p^2)\), so the difference tangent is third order and scalar second order. This gives an exact soft kinetic normalization check. At hard momenta neither remainder is small. Hence this identity is not a uniform all-scale irrelevance statement for an interacting source or a vacuum-relative Pfaffian division.

## 3. Actual retained mass response and what still needs calculation

For a raw homogeneous centered mass word W of slot count 2, \(({\cal E}_F+2)W=W{\cal E}_F\). Thus the degree part of the actual Euler-marked coefficient transfers exactly to \(({\cal E}_s+2)\Psi_s^W\). The remaining part is the literal distinguished single-kernel source of §2, integrated on the SAME original masks, packing and gauge weights by the already derived Rectangular(8) derivative and all-rank pairing (2). A physical mass combination uses its actual B_N on both chiralities; slot count two is independent of its finite mixing. At the output reference \(\Psi_H\),
\[
 {\cal E}_G\Psi_H=(\dim G_+-\operatorname{Tr}H\Gamma)\Psi_H
                  -d\Gamma((1-H)\Gamma H)\Psi_H.
\]
The scalar and tangent must both be retained. In contrast to axial charge, the latter is generically nonzero. Commuting the Euler degree through a complete ordinary slot polynomial is exact and counts its actual total slot number, but does not remove this graph tangent or the reference scalar's gauge covariance at later integrations. The connected original constant-profile mass read is the sum of this complete degree response and the actual integrated single-kernel remainder. It is not simply zero or the bare -mass derivative.

The primary Columns §1 says the prescribed P tests short labels with cutoff \(\lceil L(J_s)^{1/3}\rceil\), with the same alignment/full placements and actual indicators. §2 explicitly keeps long terms and indicator changes in original estimates even when parent is short. The weighted Euler substitution identity provides a genuine termwise profile difference on the existing paths, but the reduction to local original short field reads still requires the same-supported realization of the output occupied reference and the reference graph/pair compensation. The single-kernel remainder avoids the \(\Pi^2\) regrouping issue at birth; it does not license dropping propagated long supports, changing their anchor, or claiming arbitrary support representations have the same P. A finite numerical evaluation must retain the complete R_E source and all scalar/reference contributions via the recorded matrix evaluator, then apply the actual original pair inverse. No separate convergence of raw alpha coefficients, no unsupported zero or E12 score.

## 4. Direct centered characteristic first-order evaluator (no reference trace at the original fine birth)

The original Words (1),(2) and Chain (1),(2),(4), exact Chain source path overlap_occupied_chain_dec24.md at 80180b, exhibit a useful alternative to the occupied tangent evaluator. In the actual orthonormal source convention the finite characteristic transform \(\Phi(v;\eta)\) is unitary; \(X_j^\dagger\) is exterior right multiplication by \(\eta_j\) and \(X_j\) its right adjoint contraction. Consequently the compensated original neutral scalar FE operator on its unmarked fine wedge can be written
\[
 (2h_N^{-2})^{-1}R_E^{[0]}\Psi_\Pi
    = X^{\dagger T}(1-D_d)X\Psi_\Pi .
\]
Here the notation \(X^\dagger\) means the column of individual adjoints as in Words, and no ungraded transposition passes odd factors. This equality is the already calibrated original trace-CAR cancellation, not equality of the two operators on arbitrary kets. For the axial row replace \(1-D_d\) by \(\Gamma(1-D_d)\). Thus, in the centered characteristic formulation, there is **no independent fine scalar trace at all**, because \(X^\dagger_i X_j\) is the normal ordered first-order operator in coefficient space. Its identity part is exactly the source total (Euler) degree; for axial the signed chiral degree. The remainder has a single literal D diagonal kernel, \(-X^{\dagger T}D_d X\), retaining the actual path labels. In particular this representation does not derive the correction by changing the bare Gaussian normalization or the auxiliary contact in Chain(1).

For an ordered raw centered mass word W of two slots, use W on the left of this operator, exactly as the literal FE insertion order. Commuting the differential through W is ordinary CAR: the pure Euler degree term yields the just-derived \( ({\cal E}_F+2)W\), and the \(D_d\) term yields the single \(D_d\) insertion acting on the full mass-marked ket plus one \(D_d\) action on each of the two original mass slots, with their original order (and the calibrated complete even field phase). For example for \(N_B=X^\dagger_i B_{ij}X_j\), \([N_B,X_k]=-B_{kj}X_j\); hence \(X_{k_1}X_{k_2}N_B=N_B X_{k_1}X_{k_2}+(BX)_{k_1}X_{k_2}+X_{k_1}(BX)_{k_2}\). This uses the original slot-index convention and a fixed source order.

The complete degree part commutes with arbitrary spin-blind characteristic substitution. The one-kernel remainder is computed exactly at each selected actual input and output by
\[
 \Phi(\mathcal C_S N_B v;\eta)=
     \Phi(N_B v;S^T\eta),
\]
with the right exterior multiplication and ordered contraction performed BEFORE the specified substitution, and with the same kernel entry B and original marks. This is finite and all-rank, including hard aliases, and does not involve a differentiated conditional Pfaffian quotient. A single finite physical mass combination enters linearly in W only after this calculation. The degree part can be represented this way throughout the complete source program; on an interacting output characteristic it is still total source degree, not the coefficient slot degree of an arbitrary exponent multiplying a fixed reference wedge. To compute the connected degree coefficient one must use the actual original reference graph and all local pair contractions. This does not identify its original short read with a convenient support reconstruction.

Clarification for §2: the scalar \(-2c^2s^2\) is per ONE complex occupied direction of a matched pair; the full quaternionic pair has two such directions and its scalar trace is \(-4c^2s^2\). No factor changes in the tangent per direction.

Independent audit 944math, Dec28: narrow ACCEPT §§1–3 exact bidegree, same-sign weighted S substitution, single-kernel identity and matched pair, with precisely this complex-direction scalar convention. Genuine coarse reference Euler graph remains; no short-read simplification or coefficient zero. §4 explicit characteristic evaluator added separately for audit.


## 5. Explicit original connected response in the *actual* particle–hole normal symbol

The primary Integrand2d7533f6e81eb64d8a9b608248764072445d4367 §§1–3 fixes the actual output reference at the independently repaired output field \(U_*\), \(v_s=e^{-I_s(U_*)}\bigwedge(1+C_s)\Psi_H,\ H=P_M(U_*)\). Its polynomial multiplier is the displayed (1) evaluated in the output exterior algebra \(E_H\): the particle and hole generators are the **actual occupied/complement excitations**, not the raw centered X letters. In §2 the independent coarse repair is a fixed external argument in the conditional integration. Thus at the final held reference one can make the degree response more explicit, without mistaking its particle–hole differential for a simple slot-count derivation.

Choose orthonormal occupied vectors \(v_j\) and complementary \(u_i\). Write the normal exterior generators \(p_i=a^\dagger(u_i)\), \(h_j=a(v_j)\); their adjoints kill \(\Psi_H\). Denote their left exterior contractions by \(\partial_{p_i},\partial_{h_j}\), with the order of the two contractions fixed by the operator product. For an arbitrary one-particle matrix A, conjugate by the actual displaced graph \(C_s=(1-H)C_sH\):
\[
 \widetilde A=(1-C_s)A(1+C_s),\qquad
 e^{-d\Gamma(C_s)}d\Gamma(A)e^{d\Gamma(C_s)}
                 =d\Gamma(\widetilde A).
\]
The scalar factor \(e^{-I_s}\) commutes with this operation. In the formal exterior algebra the exact differential operator is
\[
\begin{split}
 d\Gamma(\widetilde A)
  ={}&\operatorname{Tr}\widetilde A_{hh}
      +\sum_{ij}(\widetilde A_{pp})_{ij}p_i\partial_{p_j}
      -\sum_{ij}(\widetilde A_{hh})_{ij}h_j\partial_{h_i}\\
     &+\sum_{ij}(\widetilde A_{ph})_{ij}p_i h_j
      +\sum_{ij}(\widetilde A_{hp})_{ij}
                       \partial_{h_i}\partial_{p_j}.
\end{split}
\]
The first line is the normal ordering of \(a^\dagger a\) within each band (occupied block uses \(\bar h_i h_j=\delta_{ij}-h_j\bar h_i\)); the mixed blocks are respectively two creators and two annihilators. This is exact on every polynomial and no reference determinant or inverse occurs beyond the fixed occupied basis. For the Euler degree \({\cal E}_G\), take \(A=-\Gamma\) and add \(\dim G_+\) to the scalar. For an axial number take \(A=-1\). The Euler linear and quadratic differential pieces are thus explicitly known in the actual output reference. They do not involve guessing a coarse wave fit.

Let \(P\) be the complete unmarked regular multiplier relative to this actual \(v_s\), and \(PW\) its first mass-marked coefficient in the same exterior algebra. On a regular component write \(P=e^E\) with its actual total scalar and polynomial exponent. For the degree insertion transported from the original fine Euler row, the mass coefficient carries the additive \(+2\) from \(({\cal E}_G+2)\Psi_s^W\). Separate the above operator into multiplication M (scalar plus two-creator graph), first-order derivation L, and second-order Q. The **connected degree response at the final held output reference** is exactly
\[
  (2+L)W+Q W+P^{-1}
      [Q(PW)-(QP)W-P\,QW].
\]
This follows by subtracting \(W P^{-1}{\cal E}_G P\) from \(P^{-1}({\cal E}_G+2)(PW)\). Both scalar and graph multiplication cancel algebraically at this final output, because they are common multipliers in the actual exterior algebra. The bracket is the exact second-order Leibniz cross contraction with the unmarked exponent; for an even P and even W the ordered contractions above give its signs by the graded derivative rule. There is no claim these multipliers could have been independently canceled before LATER gauge integration. On the actual exceptional packing use the undivided version \( ({\cal E}_G+2)(PW)-({\cal E}_G P)W\); do not divide by a possibly zero packing scalar. This formula is valid conditional on the actual same-reference polynomial decomposition of the first source, which Integrand (1) supplies at its regular fixed output. Its numerical read still uses the original masks, paths and local data.

At literal flat principal constant external modes \(H=P_-\), \(C_s=0\), hence \(\widetilde A_{pp}=-1\), \(\widetilde A_{hh}=+1\), \(\widetilde A_{hp}=0\). In this principal block \(L=-{\cal N}_{\rm slots}\) and \(2+L\) vanishes on a two-slot compact mass. The hard off-principal contraction pieces and their cross term with the interacting old exponent are genuinely present in the full reference formula; the principal identity alone does not eliminate them. The single-kernel remainder from §2 is additionally propagated and added exactly once. Therefore the entire normalized fixed-fit Euler response can be obtained from (i) this explicit finite differential at the held original output, (ii) one actual propagated \(D_d\) correction plus its ordered mass-slot commutators, and (iii) their genuine signed long/rare/reference coefficient ledger. This removes any need to differentiate the fitted beta or invent a universal mass running response, but it does not yet evaluate its original short scalar/mass coefficient or prove a bound on the full bare Euler null amplitude.

Binding independent 944math audit of §§4–5: ACCEPT the right exterior characteristic ordering, CAR commutator, held-U_* normal differential signs and connected regular formula. For the exceptional clause, the first mass coefficient is an independent Z and need not factor as PW if the scalar of the packing vanishes. Use the actual full original source partition polynomial, or its undivided numerator \(P({\cal E}_G+2)Z-Z({\cal E}_G P)\) where that combination is needed. The earlier expression with W in §5 applies on a branch where such factorization is already given; do not manufacture W by division on a singular branch. This supersedes that exceptional wording. Hard Q/graph, single-kernel remainder and short support remain genuinely required.


## 6. The original wave derivative is the exact degree comparison (not a re-fit)

Integrand2d7533… §1 explicitly applies \(e^{zn/2}\) in centered characteristic degree n, and identifies it with \(e^{z\dim G_+/2}\bigwedge e^{-z(P_+-1/2)}\). Since \(n={\cal E}_G\), the Euler degree insertion is exactly **twice the derivative in the final output wave parameter**, with all incoming source weights, labels, physical word conversions and output reference frozen. If the first mass was already inserted before this final multiplier, the propagated \(({\cal E}_G+2)\) acting on it adds a further factor two. In the same full normal coefficient notation the regular comparison is therefore
\[
     2W+2\partial_z W,
\]
where W(z) is the connected first mass coefficient divided by the same regular unmarked multiplier, with this *only* an output wave after the original word. On exceptional components keep the complete linear source derivative before taking the original partitions. The physical prefactor on the bare R_E is \(2h_N^{-2}\) times this expression. This identity is merely differentiation of the actual finite source polynomial; the fitted z remains the actual value, beta and all old terms unchanged.

There is an actual primary **unit normalization for the degree comparison itself**. Wave98e52052436fd601bd05b5449c38bdfced0c89c0 §§1–3 and Normalization6b5b14e9c0e6589d5c0e25181db3a5b9460f3299 §2 supply on a prescribed common list
\[
 \|E'(z)-E'(0)-z{\cal D}\|_A\le pg|z|,\qquad
 W^\chi_{q_f}({\cal D})=-1+O(q_f),
\]
with the full actual free graph stencil \({\cal D}(p)=-(1-P_M)P_+P_M\). Cauchy on the same wave disk, at the fitted z in its inner half, gives \(\|\partial_zE'(z)-{\cal D}\|_A\le C pg\); apply the actual finite wave reading bound \(C_w/h^2\) to conclude \(W^\chi_{q_f}(\partial_zE')=-1+O(q_f+pg/h^2)\). Here \(E'\) is BEFORE the short-moment paired copies of Wave §3. Its unit derivative is not zero just because the fitted unmarked normalized E always has a zero short read. The paired copies are kept fixed for a marked source unless their actual derivative is included with its compensating long/failed entries. This proves a nonzero actual normalized kinetic derivative of the native wave, including its same-list comparison and restoration conventions, not merely a free slope fixture.

For the raw Euler FE row, the additional single-kernel D_d remainder of §§2,4 still has to be transported and included. Its bare flat soft tangent is order three and constant-profile spin kinetic read of degree one vanishes in the complete free model. FE674823… Lemma2(c), (7)–(10) already give the original raw effective FE vector approaches its bare classical coordinate; they do not bound the inverse normalized physical null coordinate or the propagated D_d remainder in the fixed pair response. Nor does the exact output-wave comparison permit deleting the original fine active source-root support from the short label read. Thus the native unit wave normalization is a concrete comparison/denominator for a future calculation, not a proof the fixed-old Euler contact is a constant or that its physical null-coordinate amplitude stays bounded. A rigorous closure would require either a same-supported degree insertion read plus a relative D_d old-history bound in the actual mass and scalar column norms, or the direct full finite read of the exact Euler differential and kernel remainder. No refitting or auxiliary scheme change is used.

Independent 944math audit Dec28: §6 narrow ACCEPT exact centered wave generator and +2 mass factor, native same-list harmless frozen wave derivative denominator before paired short moment restoration. No separate support or physical null normalization inferred.
