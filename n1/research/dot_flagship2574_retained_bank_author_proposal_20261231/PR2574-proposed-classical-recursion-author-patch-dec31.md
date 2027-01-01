# Proposed source patch for author PR #2574 (not applied)

Target exact 7d81afbff42bf8e77c69ba8e62dc60882bc6fc5a. Add the following `proofs/gauge/classical-recursion.md` and link from loop.md §7 line271 after the current (C′) discussion. Keep the current status of (J),(A),(C′) until the named uniform stationary input is supplied in this file/its linked proof. The patch isolates a finite retained recursion, proves exact local comparison and mask reduction, and specifies the missing uniform input; it does not replace the author's whole article or claim old physical law identification. Exact full supporting source notes are pinned in PR2574-actual-classical-remainder-three-source-manifest-dec31.md and the subsequent actual fixed-cluster and retained-bank notes. Author independent mathematical peer ACCEPT for remainder, local Bianchi, all-slice and fixed-cluster math. No native replay.

--- proposed new proof text ---

# Finite retained classical recursion and the local comparison

The classical action at a lower level need not be the exact iterated critical action at all orders. We retain a covariant base and the cubic and quartic curvature polynomials. Terms of higher order are put in the regular interaction. This specifies the type of classical recursion used in (J), (A) and (C′).

### The retained action

Use the positive metric H of linear-flow.md, and choose positive constants σ(j), c_d(j) and a positive square-root contour with the stage bounds specified below. Put

```math
\widetilde H^{-1}=H^{-1}+\sigma H^{-1}d_2^\dagger d_2H^{-1},\quad
\ell=(\widetilde H-c_d I)^{1/2}.
```

Since d₂d₁=0, we have exactly H̃d₁=Hd₁. The unmasked classical action below the first level is chosen to be

```math
\frac{c_d}{2}\sum_p r_p^2+
\frac12\sum_o\left|\sum_p\ell(o,p)\,\operatorname{Ad}(V(\gamma_{op}))k_p\right|^2+
C_3+C_4,
```

where C_m is a homogeneous degree m polynomial in transported curvatures with absolute exponential coefficient norm, all color and signed-coordinate symmetries, and complete path labels. The first level remains exactly the Wilson action. For real fields the terms are evaluated with their actual support masks as in (J′).

There is a direct conversion to the quadratic presentation of (J). Expanding the square, the flat pair coefficients are H̃, since c_d I+ℓ^†ℓ=H̃. The change from a pair of root paths to the prescribed pair transport is a product of conjugated plaquettes and hence, multiplied by the two curvatures, begins at degree three. The direct term changes by c_d r_p⁴/8, since r_p²−|k_p|²=r_p⁴/4. The kernel n=H̃−H has d₁^†nd₁=0. Applying the local chain decomposition of loop.md, Lemma4 and the covariant cube identity gives local terms of degree at least three. Expanding these fixed same-level changes through degree four expresses the retained action in (J); the remainder belongs to the same fixed base presentation, not a new history of higher degree coefficients. Absolute kernel convolution and fixed path powers preserve a smaller positive exponential rate. The retained original C₃,C₄, not the converted pair-presentation coefficients, are advanced at the next stage.

### Uniform stationary input

The following finite bank estimate is proved in the companion proposed `classical-stationary.md` (the independently reviewed actual stationary proof source, to be adopted together with this patch). For each admitted neighboring smoothing pair j,j′ choose stage widths and constants before L such that the actual stationary interpolation and joint inverse, the nonlinear predictor derivatives, and the actual C₃,C₄ transport/lift produce the successive canonical arrays with

```math
R'_3\le C_j(1+L^{-2}R_3),\qquad
R'_4\le C_j(1+L^{-2}R_3+L^{-4}R_3^2+L^{-4}R_4).
```

Here R_m is the absolute exponential norm of the actual numbered rooted curvature paths; no integration-volume norm is meant. The output arrays must match the unmasked stationary action's degree-three and degree-four ordinary potential coefficients, with the quartic coefficient of the newly constructed cubic term subtracted before constructing C₄. This is a statement about the actual physical retained action, not an arbitrary input polynomial. The step constants and positive widths work for both permitted index transitions, including any fixed first special step separately. The companion proof uses centered joint minimization, complete cubic-force quadratic exchange, actual Ward syzygies and the simultaneous Laurent lift. A lower-jet identity without these coefficient estimates does not supply it.

With this estimate, choose the caps R₃, R₄ larger than fixed multiples of the step constants and choose L large enough for each inverse-power term at the chosen caps to be smaller than its allotted margin. These invariant balls propagate the two arrays and their widths. The same-level base conversion just proved has uniform coefficient bounds, so (J) follows for this retained choice.

### Local analytic estimate

For the short terms use the actual finite charts in expansion.md and fluctuation.md. Write b for the localization radius. For fixed derivative order, unscaled complex link-log radius ε=c_L(1+b)^−d, with d sufficiently large, controls every short transport since its length is O_L(b) and its norm is at most (1+Cε)^{O_L(b)}. Actual predictor operations are analytic in their fixed finite weak charts. The affine window F is continued with bilinear transpose, not a nonreal conjugate transpose. Its true flat positive gap is bounded below uniformly in the admitted no-hole slice. On the true window of O_L(b⁴) sites the matrix perturbation is bounded by ε times a fixed polynomial in b by the inherited absolute row bounds. Choosing d larger gives perturbation less than half the flat gap. The inverse, mean, symmetrized covariance and their fixed derivatives have polynomial bounds by Neumann and Cauchy estimates on a smaller ball. Only the true local window and support enter this estimate.

In an actual affine row the exact nonlinear vector differs from La+f by terms of degree at least two and genuine cut tails. Hence the difference of its squared energy is O(p t³) with normalized derivatives. Each occurrence of a cubic or quartic transported curvature contributes O(p t³) or O(p t⁴), also after normalized derivatives: undifferentiated curvature has size t and every positive-order variation in a direction of size t has at least one t; path derivative factors are powers of the true length. The absolute path weights pay the root-to-hit count and the cover enlargement. Long tails cost p exp(−c_L b). This proves (A) for the chosen local action and actual rows, conditional on their inherited coefficient bank and the actual finite predictor/window inputs.

A short analytic germ with Taylor polynomial through degree four removed has normalized derivative bound p t⁵. Indeed, differentiating its remainder j<5 times in unscaled arguments leaves 5−j argument factors, while the chain rule inserts j normalized variations of size O(p t). For j≥5, use the corresponding unscaled analytic derivative and j such factors. The common numerical profile has radius polynomial(b)t, so its derivatives cost inverse radius once and are paired with variations of the same arguments. Thus after multiplication by y the bound is p g³, since t=g S. This uses the unscaled analytic hull independently of (3.2).

### Local stationary comparison

In the intact sector let Q=½|La+f|², τ=∂T(ā), B=∂²T(ā), ε=FC−I and d=−Cτ+CBCτ, with actual symmetrized window C and ā=−Cj. The true normal residual is −εj, and τ,B start at degrees two and one, apart from the genuine cut tails. Expanding each actual row at ā+d, group the linear Q terms by their true active link; their sum is −εj·d. The remaining quadratic/linear correction satisfies the exact identity

```math
\frac12d^TFd+\tau^Td+\frac12\tau^TC\tau
=\frac12(d+C\tau)^TF(d+C\tau)-d^T\epsilon\tau-\frac12\tau^TC\epsilon\tau.
```

The first term on the right has degree at least six; the other two are cut tails. The T remainder has degree at least five. Including CBCτ gives the correct individual stationary row Taylor coefficient through degree four, not merely the correct sum. A permitted tree change is the actual root-fixed gauge transformation, and every physical scalar row of the uncut stationary action is invariant under it. On the weak minimizing branch the actual predictor ignores physical selection tags, so each such canonical row coefficient is the same in every tree slice. Exponentially small window derivative-path tails allow replacement of the selected short coefficient rows by these canonical physical coefficients. Thus the translation-summed cancellation below is valid for any permitted slice, not only after averaging.

We now state the exact local conversion used for their difference. Polarize all numbered curvature occurrences and anchor at the last physical slot. Under the common good hull, canonical path exchanges raise curvature degree. In each degree n=2,3,4 the resulting Laurent tensor B in n two-form arguments has momenta z_n=(∏_{j<n}z_j)^−1 and total contraction ∏_j i_j B equal to the ordinary potential coefficient, where i_j contracts by z_j−1. The uniform stationary input makes this coefficient exponentially small after the cut. The simultaneous exterior lift produces a tensor B₀ of comparably small coefficient norm and the same contraction. The null part N=B−B₀ is a sum Σ i_j C_j. For n≥3, put I=∏_{j<n}i_j and first lift i_n on I N while preserving independent closure; the obstruction after setting the last independent variable to 1 is top exterior degree four in the dependent argument, where contraction is injective away from zero. Independent lifts then give C_n, and the independent projections P_j=E_j i_j telescope to represent N−i_n C_n as Σ_{j<n}i_j C_j. For n=2, its identity-momentum null tensor is fully alternating by polarization of the two contractions; reflection makes it zero. Single lifts and the degree-zero division after subtraction give the same decomposition. These finite Laurent operations enlarge short coefficient paths and their norms by fixed polynomials only.

Every i_j C_j is a true covariant forward difference, with the dependent last-slot shift implemented by translating the entire rooted term and its mask. The alternating cube sum of six actual transported curvature variables begins at degree two by the product identity around a cube. Replacing this difference raises curvature degree by one. Iterating degrees two through four leaves only fifth+ local terms and the exponentially small cut tensors. Together with the analytic estimate above this gives precisely (C′) for the intact sector.

### Masks

Choose the coefficient-path inner cutoff b/K with K fixed above the finite Laurent and transport enlargement constants; actual long tails continue to be estimated with their true masks. Keep every wide analytic remainder on its original complete support. Only move short cubic/quartic polynomials between their original good mask X and own smaller numerical good support Y. The exact identity when Y⊆X is

```math
1_{G_X}P=1_{G_Y}P-1_{G_Y}1[\operatorname{Bad}\cap(X\setminus Y)\ne\varnothing]P .
```

For other placements first use the actual common union. On the actual support reservation Y of radius≤b and old mask of radius≤30b with bounded root shift≤b, all flags in the union belong to the same actual coarse cluster (seed balls have radius100b). With fixed supplied cluster K this indicator uses its actual flag indices; the full test roster is already contained in the actual witnessing seed ball. Numerical polynomial reads are within32b of that flag. Every attachment therefore belongs to one actual compulsory seed cluster. The absolute anchor sum is at most p t³|K|; summing K inside D_i costs at most p t³ m_i. In (11) of rough.md the existing quadratic base and price are unchanged, and this additional degree≥3 cost is absorbed by the existing margin for delayed coupling. If the reallocation is after the bulk logarithm, the same attachment is in the output forced family, not also in the input energy. No indicator is differentiated.

--- end proposed proof text ---

## Exact unresolved source before promoting status
The author patch is paired with the actual stationary quantitative mathematical proof source; to adopt it the author must connect both to the exact same chosen physical bank/row and masking conventions, not treat them as external assumptions. The actual earlier native/analytic bank has source-level candidate recurrence and peer-reviewed math; full author physical roster rebind must implement true κ=α, ordinary J, same root patch, same actual weighted metric and finite canonical inputs, exact unmasked vs strict chosen mask representation, actual cut coefficient truncations and true support reservation. The finite null decomposition and mask price have source proof but no full native reentry. The original line4134 explicitly states μ=L^-1, so the inverse powers in (9.25) are exactly as displayed. Preserve SOURCES.md status until the author adopts and proves the complete recurrence. Do not change their branch directly.


## Companion proposed `proofs/gauge/classical-stationary.md`
Use the mathematical source PR2574-actual-before-L-stationary-C3-C4-recurrence-proof-source-dec31.md SHA5396f3db34eac9091199b3773238450ea5625f2b4261e005c367ffe534e66d0c §§1–5, converting only references/headers to author's file names and preserving all actual equations. Author independently NARROW ACCEPT the integrated recurrence, including actual physical joint completion and arbitrary-source cubic force, width and invariant caps. This is a source candidate for the companion proof, not applied to author PR. New source registration is still necessary at exact current #2574: verify all actual H/frames/row/symmetry/periodization and inherited physical kernel assumptions correspond to the same weak kernel and strict masks in this branch; actual owner and generated forms then connect the local C′ theorem. Review the two files together before changing status in SOURCES.md. Parent has all precise note SHA and dependencies; no merge or score implied.
