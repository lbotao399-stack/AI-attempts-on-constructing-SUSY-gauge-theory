# Opposite-handed physical curvature-square action in an exact derivative/kernel basis

Research only, December 28. Same selected \(e=0\), massless all-axis-AP, common physical separated source family as the frozen signed QO theorem. The purpose is to determine the entire physical **opposite-chirality output space** and an exact two-component action formula, retaining the independent lower Ward coefficient rather than guessing it from the one-loop left-handed anomaly.

## 1. Original source spaces, actual spin decomposition at leading order

Use exact Fields blob 62a24320746e84e9a011578754baed6f9886bbbd §1(2)–(5): gauge-invariant radial-jet multilinear types, invariant color contraction, covariant centered differences, full numerical short read including all field/profile slots. The original local stencil considered here is the symmetrized same-chirality one-derivative bilinear of dimension four,
\[
    Y^{\rm raw}_{abc\dot\alpha}
        =\sum_A X^A_{(a}D_{b|\dot\alpha|}X^A_{c)} .
\]
It is a nonzero original type with two distinct ordered spin jet slots, not the derivative of the scalar bilinear. At highest \(+++\) it is \(X_+D_{+\dot\alpha}X_+\); differentiating \(X_+X_+=0\) is the sum of two opposite odd terms and does not make this ordered stencil zero.

Algebra blob 5d6e73239bb2937d3225e85794f27910c7446791 §1(2)–(8), Lemma 1(9), includes the charge-two one-derivative spin bilinear sector of dimension four, with its free nulls and proper signed-permutation representations. Its \((3/2,1/2)\) and \((1/2,3/2)\) components each occur once in the free quotient. There is no lower weight/profile of this spin. At dimension \(9/2\), charge \(+1\), physical spin \((2,1/2)\), the only free top types are
\[
 A_{abcd\dot\alpha}
    = \sum_A F^A_{(ab}D_{c|\dot\alpha|}X^A_{d)},\qquad
 B_{abcd\dot\alpha}
    = \sum_A (D_{(a|\dot\alpha|}F^A_{bc})X^A_{d)} .
\]
A dotted curvature or three spin letters cannot supply spin 2 on the undotted indices; a lower odd field with one profile derivative contributes the total derivative of K already represented by \(A+B\). There are no other lower odd fields. The free Bianchi and Weyl equations impose contractions, not these completely symmetrized highest fields. To check independent free rank, take on-shell complex plane-wave momenta \(p_{a\dot a}=u_a\tilde u_{\dot a}\), \(k_{a\dot a}=v_a\tilde v_{\dot a}\) for the gauge and spin letters, with \(u_+=v_+=1\), respective nonzero undotted curvature \(u_a u_b\) and spinor \(v_a\). Then the amplitudes of \(A_{++++\dot\alpha}\) and \(B_{++++\dot\alpha}\) are proportional to the independent dotted vectors \(\tilde v_{\dot\alpha}\), \(\tilde u_{\dot\alpha}\). For each chosen dotted component choose one nonzero and the other zero. This is the standard polynomial on-shell test of the actual free null quotient (Older fields PR955 Lemma 1), not a complex momentum assumption about physical correlators. It implies rank two, hence a finite family of real separated reflected profiles with a positive free Gram on these two directions.

For the actual spin multiplicity, use the physical Spin(4) angular-stress action of Cubic rotations blob 761076e776bd379ccd248d98130a9c9072e2fe91 Theorem 1, Higher action blob 291da9587c301e16e86a6a5c23bbd411f8a86413, and the exact common-domain PR955 Older fields blob 9619a59c52f07cfea9d24405b46bfa1a675e0575 Theorem 2(10), Corollary 3, including all physical separated fields through \(9/2\) and the original current/charge selection. This exact action is not inferred merely from a finite hypercubic representation. To justify the multiplicity transfer, the following leading finite-list argument suffices (the stronger previously audited high grade-1 generator model is not needed).

Choose actual Common moving full field/profile coordinates \(E_s\) of Schedule short distance blob 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2 Theorem 1(9), quotient by the actual null space (which converges to the literal free null by its finite separating Gram argument). A fixed free complement remains uniformly transverse. For all the following shell/spectator tests its free Gram is nondegenerate. The normalized physical symmetric conserved stress vector in these coordinates has leading canonical gauge-plus-spin form: if its coefficient norm were unbounded, divide by that norm and take a subsequence. The normalized conservation identities and the free finite-list comparison force that limit into the free conserved symmetric stress kernel, spanned by the two sector stresses \(T_F,T_X\) (the actual independent conservation matrix supplier has already established this kernel, excluding the possible \(\partial R\) tensor by its nonzero divergence and respecting the literal derivative quotient). The exact original translation Ward on a pure gauge and a pure spin moving field, with separated finite detectors of their nonzero derivatives, forces each coefficient of this divided limit to vanish, contradiction. Thus the physical coefficients are bounded and the same two translation Ward tests force their limits to be the two unit canonical sector coefficients. This uses any moving coordinate field as an exact linear combination of fixed physical source fields for each level after the physical limits; it does not assume a moving microscopic equality. There is no weight-two gauge-invariant improvement scalar. A term proportional to the numerical identity has been centered, and therefore contributes neither angular nor translation shell. Keep the full derivative/profile subspace in applying the free conservation kernel.

Now evaluate the exact physical angular generator on the complete moving finite-basis fields of weights at most \(9/2\), using the same stress shell and separated detectors and the compact profile orbital subtraction of Cubic rotations (3). The Common finite-list leading estimate applies to this entire fixed list; the just-established canonical free stress limit acts on the free field monomials by their ordinary vector/spin rotation, including literal derivatives. In the uniformly nondegenerate finite Gram, the conjugated physical generator matrices converge to these free generator matrices. This reasoning requires only the leading comparison, not an \(o(g^2)\) comparison or pointwise stress estimate. Since the group is compact and connected, its matrices on fixed finite spaces are obtained by exponentiating a finite set of generators; convergence of these finite generator matrices implies convergence of characters on the group (use bounded local exponentials and a finite chart product cover). Integer character multiplicities therefore agree with the free ones, which are fixed on the physical quotient. In particular the \((3/2,1/2)\) charge-two source line and the two \((2,1/2)\) charge-one odd output lines have precisely the multiplicities above.

Choose \(Y\) as the actual fixed-reference \(Y^{\rm raw}\) column of the original prescription projected by the exact physical Spin(4) action onto this unique multiplet, with any specified nonzero original finite normalization. One may choose a sufficiently fine **fixed** interior reference and project its literal Y source; the leading multiplicity comparison ensures nonzero, and it is then held fixed for all subsequent physical scales. This is not a refitting of Y or a declaration that bare H aliases are zero. The statement applies equally to an earlier specified nonzero field in the same original physical line, with its own fixed normalization.

## 2. Exact two independent physical fields in the output

Fix the original physical \(K_{abc},O_{abcd}\), and the current/charge normalization of the earlier signed QO theorem. The exact current algebra at these separated physical sources is
\[
 \{q_+,\bar q_{\dot\alpha}\}=a_Q\,\partial_{+\dot\alpha},\qquad q_+^2=0,
 \qquad q_+K_{+++}=u O_{++++},\quad u\ne0,
 \qquad q_+O_{++++}=0.
\]
The last equality is the exact highest curvature-square result, not a tree approximation. Since \(\bar q_{\dot\alpha}K_{+++}\) has weight four and spin \((3/2,1/2)\), charge two, uniqueness just established gives an exact scalar in this original fixed Y normalization:
\[
                     \bar q_{\dot\alpha}K_{+++}=\rho Y_{+++\dot\alpha}.
\]
This is a physical separated field equality; \(\rho\) is a fixed scalar of this selected scheme. It is independently a lower Ward coefficient, not defined from the opposite-handed O action. For example select fixed smooth \(f,W\) with \(\omega(Y(f)W)\ne0\) and a separated compact current plateau \(\chi\), then
\[
        \rho=\frac{\omega(\bar J_{\dot\alpha}(\partial\chi)\,K_{+++}(f)\,W)}
                       {\omega(Y_{+++\dot\alpha}(f)\,W)} .
\]
Likewise \(u\) is the original \(q_+K/O\) Ward ratio. The current phases and original point/profile order are the ones in the preceding physical theorem. Neither ratio introduces a new source scheme nor assumes a finite-cutoff gauge/fermionic split.

Define the two fixed physical output fields
\[
 P_{\dot\alpha}=\partial_{+\dot\alpha}K_{+++},
 \qquad N_{\dot\alpha}=q_+Y_{+++\dot\alpha}.
\]
The latter is the actual physical charge action on an independently specified original weight-four source; this action is provided as a separated field by PR955 Corollary 3(c), so it is not an ad hoc definition involving \(\bar q O\). Both fields are in the same weight-\(9/2\), charge-one highest spin channel. Their independence follows from the leading free charge computation below; in particular they form the actual two-dimensional physical highest output space, not just an abstract free basis.

By exact translation commutation and nilpotence on separated physical sources (using nested shells, or the exact charge algebra on the stated physical domain),
\[
                      q_+P_{\dot\alpha}=u\partial_{+\dot\alpha}O_{++++},
             \qquad q_+N_{\dot\alpha}=0.
\]
The derivative of O is nonzero by its reflected free Gram/translation identity. Thus the \(q_+\)-kernel in this output is precisely the one-dimensional \(N\) line, and the derivative line is not in it. These identities on P and N require no separate claim of an arbitrary new coincident weight-five source action.

Using the actual mixed superalgebra on K and the exact \(q_+K=uO\), now obtain the full opposite-handed physical action in this fixed derived basis:
\[
\boxed{\quad
 \bar q_{\dot\alpha} O_{++++}
       =\frac{a_Q}{u}\,P_{\dot\alpha}
              -\frac{\rho}{u}\,N_{\dot\alpha}.
 \quad}
\]
The derivative component is fixed by \(q_+\bar qO=a_Q\partial O\); the independent \(q_+\)-kernel coefficient is **exactly** the signed lower-scalar ratio \(-\rho/u\), with the above independently defined original Y normalization. It is not fixed by the signed left-handed \(\kappa\); it requires the actual lower derivative-bilinear Ward normalization if one asks for its absolute fixed value. The formula does not silently set that ratio to its tree estimate.

## 3. Exact free matrix/sign and genuinely nonzero kernel component

Use Physical charges blob 3748d6370edb846beba2f360eb611057151418b2 Lemma 1(1),(3),(4). The free normalized charge at \(a_Q=1\), stripped phase is \(q^0 A_\mu=-\gamma_\mu X\) at first jet (curvature formula (3), \(c_2=-4,\sqrt{1/c_0}=1/4\)) and \(q_+^0 X_+=F_{++}/2\) (since \(c_1=2\)). The same curvature formula holds for the right charge. Use the native matrix \(F_{++}=(\gamma(F)C^{-1})_{++}\), the left-raised dotted conventions, and \(t_\mu=\gamma_\mu C^{-1}\). Direct exact multiplication gives
\[
   \bar q^0_{\dot\alpha}F_{++}=2\,\partial_{+\dot\alpha}X_+,\qquad
   \bar q^0_{\dot\alpha}X_+=0,\qquad q_+^0F_{++}=0 .
\]
This result for the opposite output is in the literal separated free on-shell Ward convention, not relying on an unidentified off-shell EOM coefficient. For reproducibility the two rows of \(\bar qF_{++}\) on \(X_+\) are \(-2i p_1-2p_2,\ 2i p_3-2p_4\); they are twice the \(+\dot+,+\dot-\) rows of \(t^\mu p_\mu\). SymPy direct matrix multiplication independently replayed these entries.

With raw highest \(K=F_{++}X_+\), \(O=F_{++}^2\), \(Y=X_+\partial_{+\dot\alpha}X_+\), odd Leibniz and ordered spinor signs therefore give
\[
  q_+^0K=\tfrac12 O,\qquad
  \bar q_{\dot\alpha}^0K=2(\partial_{+\dot\alpha}X_+)X_+=-2Y,\qquad
  q_+^0Y=\tfrac12(A-B),\qquad
  \bar q^0_{\dot\alpha} O=4A,\qquad \partial K=A+B.
\]
In particular the independent kernel term really exists and the left-handed anomaly coefficient is not the only transformation information.

Let \(k_s,o_s,y_s\) be actual signed leading moving amplitudes of the fixed original K, O, Y fields in these native component conventions. By the exact physical Spin(4) multiplicity and leading generator comparison in §1, these are the sole leading types of these particular highest components (with any subleading H alias paid in the complete normalized Gram). The physical current free phase is \(e^{i\theta_s}\) left and \(e^{-i\theta_s}\) right, with \(\sqrt{a_Q}\) factor as in Physical charges and the frozen same-physical bridge. Evaluate the two lower exact Ward identities by separated compact shells and a fixed nonzero free detector in the corresponding output channel. The Common leading finite-list theorem applies also to the full weight-\(9/2\) detector for \(qY\), with the original complete field/profile coordinates. It yields
\[
 u\,o_s=\tfrac{\sqrt{a_Q}}2 e^{i\theta_s}k_s[1+o(1)],\qquad
 \rho\,y_s=-2\sqrt{a_Q}e^{-i\theta_s}k_s[1+o(1)].
\]
Since these free actions are nonzero and the fixed K,Y,O physical classes are nonzero, this proves \(\rho\ne0\) as an exact physical coefficient (if it were zero, the left equality to its nonzero leading free detector for all sufficiently fine s would fail). The two amplitudes \(k_s\) and \(y_s\) may run; no absolute convergence of them has been asserted. Similarly \(P\) has leading \(k_s(A+B)\), and \(N\) has leading \((\sqrt{a_Q}e^{i\theta_s}/2)y_s(A-B)\). Their nonzero independent free Gram implies independence in the actual fixed physical quotient via exact leading free comparison of normalized physical representatives, as claimed.

If one strips only the actual leading moving amplitudes, the exact kernel coefficient's signed ratio obeys
\[
       \frac{\rho}{u}=-4 e^{-2i\theta_s}\frac{o_s}{y_s}[1+o(1)]
\]
and the full opposite-handed result on the normalized \(O/o_s\) has the two equal leading components \(2\sqrt{a_Q}e^{-i\theta_s}\) on \(P/k_s\) and \(N/((\sqrt{a_Q}e^{i\theta_s}/2)y_s)\). Their sum is the standard \(4\sqrt{a_Q}e^{-i\theta_s}A\) free output. This comparison is in the **same actual fixed source scheme** as the signed left-handed result; it is not achieved by defining a new Y to absorb \(\rho\). It establishes a nonzero independent kernel coefficient and the exact two-dimensional split. Its numerical fixed-scheme value still depends on the actual lower Ward ratio \(\rho/u\); a relative next weak correction for \(y_s/o_s\), and decomposition into the separately prescribed microscopic gauge and fermion/contact arms in the original fixed basis \(A,B\), have not been supplied.

No full E12.2 claim follows from this one physical multiplet and its original separated action. All actual selection and source-inclusion hypotheses of the original finite list and physical representation remain binding.

### Exact low representation / charge pins strengthening §1–2

Generation through four blob 665ec8161370442f24ec4a74efc49f2925192fb7, Theorem 2, equations (21),(22), is already the exact continuous Spin(4) representation of the physical quotient through weight four and proves its equivalence to the free character; the proof's steps 3–4 explicitly give the leading moving conjugated rotations. Its (22) lists exactly one (3/2,1/2) and one mirror, and Theorem 4(24),(25) gives the exact localized charge actions and mixed commutator for all fields through four on the stated common domain. Thus Y multiplicity and the q+=nilpotent/mixed relations on K and Y do not need to be reconstructed by the new stress argument. Only the weight-9/2 output multiplicity needs the short leading angular-stress extension, with actual Cubic generation blob 24f73b8d3d96abf7bcd961073323e04b9f25583e Theorem 1(2) extending translation through five and Cubic rotations Theorem 1(3) angular action there. On Common, all separated nested-current word tests used for the algebra contain only fields <=9/2, so their exact equality follows from Older fields(10); even if a sequential charge action on a weight-9/2 field is understood through the old higher action map into weight five, no arbitrary common weight-five field matching is asserted. Pure spaced-shell identity suffices for q_+N=0. The exact selected spinor charge algebra on the original domain, not a finite-lattice nilpotence, remains binding.

## 4. Fixed original stencil coordinates and the precise remaining read

If the original physical prescription names two independent projected \(A,B\) field coordinates rather than the derivative/kernel coordinates, take them exactly as fixed in the original reference, with all field/profile, total-derivative and equation compensation. Do **not** set the finite-cutoff covariant difference product rule equal to the continuum one: the equality \(A+B=\partial K\) was used above only at the leading free jet; the literal physical \(P=\partial K\) is defined by the actual derivative profile. Let \(M\) be the exact \(2\times2\) matrix whose columns are the physical coordinates of \(P,N\) in this original section. It is invertible by the independent physical source argument. This is not a new mixing-counterterm fit. It is determined by the original generator and derivative on the fixed source family: for any fixed separating exterior detectors \(W_1,W_2\) with invertible \(G_{ij}=\omega(A_i(f)W_j)\), \(A_1=A,A_2=B\), solve the exact matrix equation with physical read columns \((\omega(P(f)W_j))_j\) and \((\omega(N(f)W_j))_j\). The reflected free Gram guarantees a choice of two fixed sufficiently small separated profiles/detectors for which the determinant is nonzero; once chosen these profiles are held fixed before the final evaluations. No new null representative can be silently substituted on an overlap.

In that basis the **exact** physical action coefficient column is \(M(a_Q/u,-\rho/u)^T\). The \(q_+\) condition fixes the derivative component; equivalently the independent coefficient remaining in this basis is the one kernel read, obtainable from the lower Y Ward ratio displayed in §2 and this original \(M\). A numerical value is not implied by the earlier signed \(\kappa\) nor by a free Gram norm. Indeed even a finite nonzero rescaling of the independent original \(Y\) field, if one chose a *different* scheme, would send \(\rho\) to \(\rho/c\), \(N\) to \(cN\), and leave the physical action and every algebraic identity unchanged. This explains why an exact universal numerical value of the separate fixed-scheme scalar cannot be deduced from the charge algebra alone. In the original fixed Y section this freedom has not been exercised: the actual lower physical Ward read and matrix \(M\) are the remaining direct numerical inputs to that prescribed action, and the separately defined gauge and fermion/contact arms need their own original source comparison.

No normalization of \(Y\) or \(N\) was chosen to match a desired answer. The independently fixed lower raw source and exact derived output are used in a finite-dimensional physical field quotient, which is the most direct way to preserve the original scheme while exploiting the exact \(q_+\) constraint.

Independent review (944math, December 28, covering §§1–3 and final primary pins): Narrow conditional ACCEPT opposite-handed physical channel. Independently read PR955 Older fields Lemma 1 exact Common null dimension equals free 136 through 9/2 and limit-point inclusion ⇒ free complement uniformly transverse, Theorem 2(b) equality both quotients. This closes possible lifted-null multiplicity loophole; remaining angular-stress extension uses actual canonical conserved stress kernel and two unit translation Ward tests as pinned, then finite generator conjugacy/compact character convergence. Free plane-wave A/B independence valid polynomial test; Y unique through 4. Odd Leibniz: qbar K=2(DX)X=−2Y; q+Y=(F DX−(DF)X)/2=(A−B)/2, qbar O=4A. Exact mixed algebra yields (a_Q/u)P−(ρ/u)N, N closed via sequential q+², P not, ratio ρ/u∼−4e^-2iθ o/y. Keep binding actual lower fixed Y Ward ratio and angular stress source, no arbitrary Common weight-five matching, physical independent bare gauge/contact split still missing. Signed 944math.

Independent review of §4 (944math): ACCEPT appended fixed original stencil coordinate ledger. With G_{ij}=ω(A_i W_j), detector column for P or N is G^T m (so solve with (G^T)^−1 in that notation); invertible exact fixed separated Gram. Physical coefficients M(a_Q/u,−ρ/u)^T, literal derivative profile retained, no finite-cutoff product rule or normalization substitution. Different-scheme Y→cY implies ρ→ρ/c,N→cN, physical product same; not applied to original. Unknown lower Ward ratio/M and actual split microscopic arms still explicit. Full exact note may freeze under same prior conditional source and angular-stress bindings. Signed 944math.
