# R104: a genuinely local smooth adjoint decoder of the Wilson potential at the four-face rate

Original all-AP Wilson–Majorana D06 Issue #300 / PR #303, human operator Renko6626, native Dot root (no Codex). Input head 921f48a9baf19fdf102794e6c7f56e07a4db581c; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. The actual law, not a replacement SO(3) Gibbs measure, is the R78 positive compressed representative μ_r. This upgrades R84's local smooth-force estimate from exp(−κβ), κ=1.716328125, to the actual exp(−4β) four-face rate, with only fixed-order polynomial β costs. Unlike the R84 complete-adjoint conditional average, the new decoder reads only a fixed-radius guard of each plaquette. It is smooth and exactly center blind on all fields, and matches **all derivatives of the original Wilson plaquette on an open actual good set**. No Fourier/force covariance decay for the remaining neutral adjoint law.

## 1. A finite local consistency certificate

Use R84 center_quotient_covariant_transport.md, blob cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9, §3, especially its deterministic four-common-axis witness and native temporal_plaquette_transfer.md at PR53 548321c0d44bf166c895ad11d69bf25978425a54 (blob 546c14a22e50a603767f9c394d32606853f2811e, (3),(4)). Actual ALL-AP signed reflection, proper hypercubic symmetry and R78 compression imply for every set T of four distinct plaquettes all containing a common axis,

    E_μ exp((β−1) Σ_{q∈T} I_q) ≤ C β^6 + sp,
    I_q=1−c_q, c_q=tr_2 U_q/2.                            (1)

We use this only for a fixed finite family in a fixed-radius local guard. The moment comparison is safe since the test has sup e^(8β) and β=4log(N)/K, sp smaller than any fixed inverse N power. The strict mass condition of (1) holds eventually throughout the admitted strip.

For target plaquette p take a guard G_p of stored links containing the edges of all plaquettes within fixed radius (e.g. graph radius 40) of p, large enough for the R84 deterministic witness. Let T_p consist of all unordered sets of four distinct plaquettes in the guard containing a common axis. There are absolute (possibly large) finite counts of both links and quartets, independent of N, a, β. Use a translation/proper-hypercube-equivariant guard and quartet family. For large N all local cubes are the usual ones, with periodic locations treated modulo N. Two fundamental link assignments on G_p with the same adjoint assignments differ by a central sign cochain z. Extend z arbitrarily on all unused torus links. If (d z)_p=1, the deterministic R84 argument gives four changed plaquettes T∈T_p. Its seven-connected-face case counts 14 incidences among four axes; its small (≤6) closed component case uses a second parallel face in the same coordinate plane plus the four distinct adjacent cube witnesses. Every witness lies in G_p, so each flipped face satisfies c_q(U')=−c_q(U), hence

    Σ_(q∈T) [I_q(U)+I_q(U')] = 8.                        (2)

In particular, no two lifts on G_p for which ALL T∈T_p have defect sum strictly below 4 can have opposite sign curvature at p. This does not require a global positive chart, independence of any plaquettes, or the existence of a good lift on every adjoint assignment.

## 2. Smooth deterministic decoding (no conditional integration)

Let β≥4, δ=1/β. Use a fixed C∞ cutoff φ_δ(s) with values 0..1, equal to one for s≤4−2δ and zero for s≥4−δ, derivative costs O_k(δ^−k). For each fundamental G_p assignment U and sign vector z on its stored links define

    w_z(U)=∏_(T∈T_p) φ_δ(Σ_(q∈T) I_q(z U)),
    A_p=Σ_z w_z,     B_p=Σ_z w_z c_p(z U).

The sums run over ALL 2^|G_p| choices, not only flat z. For fixed U every nonzero summand is a strictly admissible lift, and by (2) they all have the same curvature sign at p. In particular if A_p>0 their values c_p(zU) coincide (the implication holds even if c_p=0). Under any center flip of held links the terms are permuted, so A_p and B_p are exactly center blind. They are gauge invariant, smooth functions of the original fine fundamental links. Choose a fixed smooth function g on [0,∞) with g=0 on [0,1/2], g=1/s for s≥1 (interpolate by multiplying 1/s by a smooth cutoff between 1/2 and 1). Define

    c_dec,p(U) = g(A_p(U)) B_p(U).                        (3)

This is a smooth center-blind, local gauge-invariant function, hence descends smoothly to the adjoint links. It has |c_dec,p|≤1 if the interpolation uses cutoff in [0,1], with |B_p|≤A_p. All fixed order derivatives in original left/right Lie coordinates have bounds C_k β^k (larger fixed polynomial also adequate). Indeed the guard has fixed finite size and each trace and all its fixed derivatives are bounded on the compact product; each derivative of φ costs δ^−1; g has bounded fixed derivatives. The exponentially large number of lift factors is an N- and β-independent constant. The expression is not a proposed computational algorithm for physical simulations.

Good open event at p:

    G_p^good = { Σ_(q∈T) I_q(U) < 4−3δ for ALL T∈T_p }.  (4)

On this event the actual lift w_identity=1, so A_p≥1 and the unique admissible target curvature gives B_p=A_p c_p(U). In fact (4) has a δ margin to the cutoff plateau. By continuity the equality c_dec,p=c_p holds on a neighborhood of every such U (indeed throughout (4)). Consequently, every ordered fixed-order Lie derivative, including those involving different links, agrees there. This is a derivative statement about (3), not merely selecting a value of c_p and differentiating a discontinuous label.

By (1) and a fixed union bound,

    μ((G_p^good)^c) ≤ C poly(β) exp(−4β) + sp,           (5)

because (β−1)(4−3/β)=4β−7+3/β. The guard can cross the periodic seam; the plaquette traces and common-axis physical temporal moment are unaffected. The all-field decoder does not assume (4) for every field. For any fixed ordered Lie derivative ∂_J, including order zero,

    E_μ |∂_J (c_p−c_dec,p)|^s ≤ C_(J,s) poly(β) e^(−4β) + sp   (6)

for every fixed s≥1. This follows from the equality on the good open set and the deterministic polynomial bounds on its complement. Derivatives outside the guard are zero for c_dec,p; constants independent of p, direction, N, mass. Equation (6) stays true for N-dependent bounded-coefficient linear combinations with their explicit support/sup prices, not arbitrary operator norms.

## 3. Actual local adjoint force, Hessian and fixed-order log jets

Omitting the fixed gauge constant, define the deterministic local smooth expression L_dec=βΣ_p c_dec,p + F_r, with the EXACT same compressed matter term. It is center blind, translation/proper-hypercube invariant and has complete interaction range O(r) as in R78; this sentence describes the expression, not a probability law. The original log density L=βΣ_p c_p+F_r is relative to product Haar. For every nonempty fixed list J of link derivatives, only a fixed number of plaquette guards can meet all links of J (use its first link), so

    E_μ |∂_J L−∂_J L_dec|^s ≤ poly(β) e^(−4β)+sp.      (7)

For order zero an extensive sum needs a volume price; in particular E|L−L_dec| ≤ V poly(β)e^(−4β)+sp. No uniform pointwise relative density or partition comparison of exp(L_dec) to the actual measure is asserted; rare configurations might dominate such a different law.

Let Y be the complete adjoint link assignment, ν the actual pushforward of μ, L_ad its log density against product SO(3) Haar, ignoring constants. On any local common choice of lift its exact log partition is F_r(Y)+log(2^(-|E|) Σ_z exp[βΣ c_p(zU)]). The derivative convention uses coordinates inherited from the common local lift; central signs do not change tangent direction. For fixed nonempty J of link Lie derivatives the repeated normalized differentiation identity expresses ∂_J log Z_center as the conditional mean of the full gauge ∂_J L plus a finite sum of conditional joint cumulants of lower ordered derivative blocks, with the original order inside blocks. This follows by ∂ E[H|Y]=E[∂H|Y]+Cov(H,∂L|Y) and the ordinary product rule (or repeated ordered derivatives of log Z, indexed by set partitions). F_r is deterministic given adjoints. Each gauge derivative block has all-field bound poly(β); replace each block by the corresponding center-blind ∂_B(βΣ_p c_dec,p). For one conditional mixed moment of finitely many blocks, telescoping the product and applying conditional expectation bounds the L1 discrepancy by a finite sum of polynomial sup factors times E_μ |∂_B(L−L_dec)|, paid by (7). Products of such conditional moments have the same bound by a second telescoping (uniform polynomial sup). In every cumulant of ≥2 blocks the fully decoded conditional arguments are deterministic given Y, so that cumulant vanishes. The one-block term becomes ∂_J L_dec. Hence for each fixed J

    E_ν |∂_J L_ad−∂_J L_dec| ≤ C_J poly(β)e^(−4β)+sp.  (8)

The first derivatives also have the squared version by (7) and conditional Jensen. For the Hessian annealed absolute row over O(V) choices of second link/color, (8) costs O(V poly(β)e^(−4β))+sp, matching the R84 quotient's induced nonlocal Hessian rate but now the entire local smooth Wilson Hessian also has the four-face rate. Fixed k higher order absolute rows may cost V^(k−1), not silently a local count for the true quotient. No uniform pointwise coercivity or actual neutral correlation bound. Lie directions need no commutativity since block orders in repeated Leibniz expansions are kept.

## 4. Physical use and precise scope

The R83/R84 scalar-transverse Haar Poisson carrier (scalar_transverse_force.md blob 55c07035b2d1933a7900a79729422c09253f7e5b, and R84 §2) involves actual bounded center-blind finite-read coefficients, compressed sea force and the literal Wilson force. Replace only the latter by ∂(βΣ_p c_dec,p), preserving the exact same μ. By (7), finite poly(β) support and sup prices, each carrier difference has L1 ≤poly(β)e^(−4β)+sp. Pair covariance errors obey the same bound by telescoping/centering and sup. Likewise for R103's actual Casimir force-current + same-edge quartic carrier (edge_casimir_force_candidate.md eb8f3aef85af1363610908d9365fc2a56f869625): replace the Wilson part, not the current or quartic. The error after the full physical compact H3 angular sum is

    O(a^−6 poly(β) e^(−4β)) + sp.                        (9)

This tends to zero on fixed P if K<8/3 and joint N^−1=36a² if K<16/3, in particular K=1, while the prior local j(c) decoder had the weaker κ rate. For any outside conditional mean of a carrier, Jensen gives the same L1 (or squared bound), uniform over choice of σ-field **in integrated actual expectation**, not uniform over every held exterior. Thus the physically paid force representation is genuinely smooth and finite-read in adjoint local variables, no ribbon/global adjoint quotient denominator for evaluation of the local mark. This is useful for a future actual fine tangential covariance estimate rather than assuming the quotient is exactly a local Gibbs law. The remaining physical o(a²) DC band or signed angular cancellation is NOT established; no tuned/graded D10 result, route/score/G change.

Live donor PR268 ade2edb5e019bc3afef1726cc1b2c18f68047dfe adds gauge-saturated deterministic tubes, overlap-only blob 6e4f6b0426ecc2b24308d1c111d524fbf1f73577; no transfer of overlap prevalence/coupling to Wilson here. 
