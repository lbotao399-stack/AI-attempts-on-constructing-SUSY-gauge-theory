# PR #1639 actual Step04 differentiated finite source contacts

Independent OpenAI mathematical/implementation donor. Exact author base 865909dca798f19008119b8e704901a53fded493; actual formal/overlay/Paper/{Pfaffian,Positivity,Chiral,Step04}.lean. This closes the explicit MATHEMATICAL source-contact derivation missing from the displayed Lean Step04 conjunction, and identifies exact native adapter obligations. Available native Lean cache is 4.19, not pinned upstream v4.32; no T04 score until actual port replay and earlier-hypothesis binding.

## 1. Literal native axial identity, derivative at every source and singular configuration

At fixed actual native lattice N, cut, regular gauge field U, put D=overlap cut U, C=onSpin chargeConj, A=chiralGenerator cut U=onSpin gammaFive*(1−D), ν=trace A=latticeIndex. Exact original definition `gluinoIntegral cut U 0 J` is the raw permutation Pfaffian of C D+J divided by the fixed raw Pfaffian of C. The latter is nonzero by original Paper.charge_ne, independent of U,J. Raw permutation sum includes the conventional constant 2^k k!; it cancels in this ratio. No inverse of D or division by p(0).

Paper.Chiral.chiralRotation is R_t=NormedSpace.exp((I*t) • A) for real t. Original chiral_identity (second Step04 conjunct) is the exact fixed-field identity

   p(R_tᵀ J R_t)=exp(I t ν) p(J), p(J)=gluinoIntegral cut U 0 J,

for every J and t, including when bare Pfaffian is zero. Its proof uses original generator_symmetry Aᵀ CD=− CD A, action_invariant, exact raw pfaffian_congr and determinant exponential eigenvalue identity. The measure transformation sign is the inverse of the displayed SOURCE identity; use the above source convention in the derivative. Since R_0=1 and R'_0=I A (standard matrix exponential at zero), differentiation of M(t)=C D+R_tᵀ J R_t at zero is the literal I times E=Aᵀ J+J A, entry by entry. Ordinary complex scalar differentiation on the real t path gives

   dp_J(AᵀJ+JA)=ν p(J).                                 (1)

No global eigenvector derivative or regularity of U with respect to J is needed; U and A fixed.

For the literal raw permutation sum R_e(M)=Σ_s sign(s)∏_i M_{e(s(i,false)),e(s(i,true))}, its directional contact polynomial at M,E is

   D_e(M,E)=Σ_s sign(s) Σ_i E_{e(s(i,false)),e(s(i,true))}
                       ∏_{j≠i} M_{e(s(j,false)),e(s(j,true))}.

All products are over actual finite ι/J pairs, including empty product. It equals derivative along ANY entrywise differentiable path M(t) at0 with M'(0)=E. Standalone receiver PaperContactDonor419.lean uses Mathlib HasDerivAt.finset_prod and finite sums, fixed normalization, and homogeneity in E; the final phase theorem differentiates exactly the same permutation-and-normalization expression under the phase path and cancels nonzero I only. No skew, invertibility or gap premise in this purely finite polynomial receiver. The actual native adapter substitutes precisely C,D,A,ν,J,R from original Chiral, converts the literal definition of Paper.pfaffian to the identical donor sum, and proves the entrywise jet using NormedSpace.hasDerivAt_exp_smul_const (at0 over ℝ, constant I•A), continuous coordinate evaluations on actual finite FieldOp, finite matrix multiplication derivative, transpose linearity. In v4.32 the exact implicit normed algebra API needs actual replay. This is an elementary actual native substitution proof, NOT a claim its Lean file compiled there. Equation (1) can also be obtained without differentiating the exponential: use congruence of raw Pf under 1+tA, derivative of det(1+tA) at0 is trace A, and original generator_symmetry cancels CD terms.

## 2. Explicit individual contact terms with arbitrary source list

For any ordered finite source labels J_1,...,J_r, define P_r(J_1,...,J_r) as coefficient t_1...t_r of the finite polynomial p(Σ t_i J_i), with independent commuting formal parameters and no division by p(0). This is a multilinear coefficient in its ordered labelled directions, defined even at zero empty term. Substitute J=Σ t_i J_i in (1), and in the derivative replace one occurrence at a time in the actual finite permutation product. Since A fixed, E(J)=Σ_i t_i (AᵀJ_i+J_iA). Exact multivariate coefficient extraction yields

   Σ_{i=1}^r P_r(J_1,...,AᵀJ_i+J_iA,...,J_r)
          = ν P_r(J_1,...,J_r).                         (2)

This is the individual axial-contact Ward identity at every fixed regular gauge field. Coefficients under t_i scaling agree because the derivative is linear in direction and no physical scalar phase is differentiated in a denominator. For a rank-two skew pair source, inserted powers correspond to ordered Berezin paired words (NP actual target finite bridge, orientation constant cancels); odd words vanish by finite degree parity. More general independent source directions use the actual polynomial coefficient convention above. Repetition and coincidence of sites/source labels cause no extra factor: distinguish formal labels, extract their product once. No singular inverse or set deletion. The actual original native index multiple four then makes finite t=π/2 physical subgroup exact on genuine B-block admitted support (index theorem separate cap/sizes), not on arbitrary unproved regular gauge sectors.

## 3. Gauge contacts are the derivative of the SAME finite gauge identity

Original Paper.step04 first conjunct states (for actual abstract Weight w satisfying its genuine hypotheses, actual cut and any finite source J and gauge test F in functional)

   functional(w,m,J,F)
    = functional(w,m, (rotate(t∘fineSite))ᵀ J rotate(t∘fineSite),
                    F∘gaugeTransform(t)).

Choose any finitely many native site Lie-algebra directions X_x and differentiable site-gauge path t(s)_x=exp(sX_x) in actual SU2 with t(0)=1. Let K=d/ds rotate(t(s)∘fineSite)|0 (actual spin-color site representation generator). Let δ_X F(U)=d/ds F(gaugeTransform(t(s),U))|0. For the actual smooth local gauge polynomial tests, all derivatives along this finite gauge path are continuous/bounded on compact finite link space. The integrand source polynomial and its J coefficients are finite continuous on original regular support (Step03 continuity); original gauge action/density invariant. Therefore differentiate the exact identity under the same finite Haar integral:

  0 = ∫ w(U) [δ_X F(U) p_{U,m}(J)
           + F(U) dp_{U,m,J}(KᵀJ+JK)] dU.               (3)

Justification requires actual F differentiable along site-gauge path and dominated on compact link space. For the physical finite polynomial tests (matrix entries and their conjugates), expand F(t(s)·U) as a finite polynomial with continuous-in-s coefficients multiplying fixed gauge functions; same for finite J polynomial, so derivative follows by finite linearity and does not need an unproved infinite-volume differentiability theorem. Arbitrary non-differentiable bounded Borel F does not have this differentiated identity asserted, only the original finite gauge covariance.

Substitute J=Σ t_i J_i and extract the multilinear coefficient to obtain explicit gauge variation of F and sum of individual pair-source contacts KᵀJ_i+J_iK, including repeated/coincident genuine sources. No derivative of D needed: original gauge covariance moved the field transformation to F and J before differentiating. Separating X by physical site displays the local finite gauge Ward tests.

## 4. Port and scope

Create actual Paper.Step04Contacts importing Paper.Step04 and correctly pinned Mathlib derivative/exterior modules. Reuse donor raw finite differential theorem by definitional equality of exact permutation sum and pair ordering (no unproved sign identity); for native axial contact substitute actual M(t) and prove matrix entry jet as above. Then express P_r via finite multivariate coefficient ring or independent scalar polynomial arguments and prove (2) by exact finite product derivative/label allocation; in gauge path source use genuine rotation and actual site generators, finite polynomial test class, original exact gauge functional, finite Haar linearity, then same coefficient identity. If the paper claim T04 requires explicit contact identities for arbitrary odd source operators and all physical tests, state the actual Grassmann exterior extension via NP top-degree bridge and prove its finite coefficient map; pair polynomial alone is not an automatic proof for a different source definition. Earlier Step03 actual target Weight bridge and index size/cap hypothesis must be discharged from actual chosen earlier lattice data. A genuine complete T04 theorem must include the exact intended statement, not merely generic derivative with new unchecked path identity. No added score based on this mathematical donor or isolated 4.19 test.

## Independent mathematical scope review

D01 separately checked the exact finite-source derivative identity, axial sign, repeated/zero-mode coefficients and gauge variation. ACCEPT at mathematical scope; note that phase 1 at π/2 from index mod four gives exact invariance of that source transformation, not an assertion that the microscopic generator is an involution or that the raw mass matrix changes sign. Actual assembled Lean 4.32 replay and physical support remain separate.
