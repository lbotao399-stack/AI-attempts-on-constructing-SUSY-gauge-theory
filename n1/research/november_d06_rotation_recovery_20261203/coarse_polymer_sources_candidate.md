# R107: all-cardinality annealed coarse bad-cell and full auxiliary Majorana source bounds

Issue #300, D06 Wilson–Majorana only; PR #303 input daef547e5591e1b795211e3bbd606057b7e64dbc. Human operator Renko6626, native Dot root. Uses the independently developed R107 native positive-lift fine witness bound; its separate proof and review are mandatory inputs. No Codex. This is an actual **annealed undivided** source-weighted polymer probability theorem, not a conditional retained-source logarithm or full RG closure.

## 1. Original positive envelope and joint rough events

At PR53 548321c0d44bf166c895ad11d69bf25978425a54, `critical_mass_subpole_signed_chessboard.md` f2f17d338387bba7ef075c905fcffe116fae9151 (3), define the positive unnormalized lifted density W_s(U) (including the gauge factor) from the native mesoscopic eigenmark contact, for each spin seam s. Fix the same constant c>0 as in (1),(3), reduced if necessary. For every fine field, including original kernels,

    e^{-βE} F_k(m,s;U) ≤ (β/c)^k W_s(U),   all 0≤k≤6V.

The positive original envelope M_s=e^{-βE}max_k(c/β)^kF_k is dominated by EVERY translated native lift; M_s is a single fieldwise nonnegative integrand independent of any test set. Its actual normalized mass lies between 1 and 1+sp by PR53. The independently reviewed mixed-grid R107 theorem establishes, for ANY set B of distinct fine plaquettes and σ≤1/8 in the regime βσ²/logβ→∞,

    (1/Z_s)∫ M_s ∏_{f∈B}1{chord(U_f)>σ} ≤ R' exp(−c_f βσ² |B|),       (1)

with R'≤1+Ce^{-c'β²} independent of cardinality, including B empty. The proof may select a translated lift after seeing the prescribed B; it does NOT claim (1) for every fixed translated W_s. We use only the original common M_s. Do not replace it by a signed functional or assume reflection positivity of its own density.

Fix δ=δβ∈(0,1/8] with βδ²/logβ→∞ (includes any fixed δ or min(δ0,β^-r), 0<r<1/2). Use exactly the normalized first ternary gauge kernel (averaged_compact_block.md 6344e448e447f0f84770451e227539759b0bad19; averaged_compact_coercivity.md 1beefc7b0e9bdb2de891f5365aa99fa1f3f5839d, both at 060bbb817a775fdffec43e2393f6dc53f626bba1). R107 reviewed upper-guard lemma: every rough coarse plaquette P with chord>δ has either a fine face f in a fixed local set F(P) with chord>σ=δ/512, or, when all fine guards good, a conditional noise failure on one of four edges. These guards are fixed from the actual four×81 rows, ≤18 faces per row plus the 9 thin faces; their diameter and cardinality C_F are absolute. Conditional on all fine U, failure at an edge in a good guard has probability ≤nβ=C(1+β)^{3/2}exp(−βδ²/256). The V links are independent given U, even if the original U reads overlap.

Given ANY k distinct designated coarse plaquettes, select a subset S of j≥k/D with disjoint fine guard sets and disjoint retained edge sets, by greedy coloring of the bounded-range intersection graph (D=1+max conflict degree independent of all β,N,k). On the entire configuration, requiring all rough original k implies all rough S. Classify each element of S into A (some fine guard failure) and S\\A (all guards good, noise failure). Sum over A⊆S and over one distinct fine witness f∈F(P) for P∈A. For the noise factors make the estimate conditional on all U, retaining the constraint of good guard for each P∈S\\A. Their retained edge sets are disjoint, hence the conditional probability is ≤(4nβ)^{j−|A|}. The fine guards that remain are distinct by construction. Use (1), now for M_s and arbitrary |A|, and sum:

    (1/Z_s) ∫ M_s(U) K(∩_{P∈S}{rough P}|U)dU
       ≤ R' Σ_A (4 nβ)^{j−|A|}(C_F exp(−c_f βσ²))^{|A|}
       = R' (4 nβ + C_F exp(−c_f βσ²))^j.

For sufficiently large β (uniform along δβ with βδ²/logβ→∞), this is bounded by R' Q^k with Q=exp(−c_0 βδ²) for an absolute c_0>0 (absorbing the guard selection D). The SAME bound holds for every subset and every cardinality, with one prefactor R', no per-pattern additive superpolynomial exceptional error. The complement in R106 cannot be discarded, but it can now be measured by genuine arbitrary-shape source-independent positive envelope control.

## 2. Local exponential occupancy and arbitrary connected animals

Let E_β(H) denote the positive (not separately normalized) gauge-history integral with fine M_s/Z_s and normalized first retained gauge K. For arbitrary coarse face set T, X_T=#rough faces in T. Use the **exact** expansion of ∏_{P∈T}(1+(e^t−1)1_rough), for any t≥0, with the bound on every joint set including empty. Then

    E_β(e^{t X_T}) ≤ R' [1+Q(e^t−1)]^{|T|} ≤ R' exp[Q |T|(e^t−1)].       (2)

In particular for ρ∈(Q,1], choose t=log(ρ/Q) to get

    E_β(1_{X_T≥ρ|T|}) ≤ R' exp(−|T|[ρ log(ρ/Q)−ρ+Q]).       (3)

A finite volume-wide substitute for the invalid all-good cutoff follows with a local degree allowance: choose ρ=√Q, t=(1/2)log(1/Q). Then Eβ(1_{X_T≥ρ|T|+u})≤R' exp(−t u−(t−1)ρ|T|)≤R'e^{-tu} for t≥1. For any polynomial-size deterministic family of T (e.g. every axis box, even wrapping, count O(N^8)), take u=ceil(C_A β/(βδ²))=ceil(C_A/δ²) to obtain an arbitrary polynomial N^-A error by choosing C_A; take u=ceilβ for a superpolynomial error uniformly on β=4logN, even moving δβ. This is stronger than the expected rough fraction and genuinely uniform in region size. No assertion that every large region is absolutely good.

For a graph of coarse plaquettes with degree Δ(β) (e.g. connect if distance≤L=β^A0), the number of connected k-vertex subsets through a given root is ≤max(1,Δ)^{2(k−1)}: choose a deterministic spanning tree and its depth-first 2(k−1)-step walk starting at root; paths cover the sets. Thus for w≥0,

    Eβ(Σ_{S connected, root∈S} e^{w |S|} 1_{all S rough}) 
      ≤ R' e^w Q / (1 − e^w Q max(1,Δ)^2)                  (4)

when the denominator positive. This is finite for all fixed/polylog degrees, and weights w=O(logβ), since βδ²≫logβ. The exact same estimate with restricted sizes k≥k0 gives the corresponding geometric tail. This charges *arbitrary connected shape cardinalities* with possible overlaps counted as such, rather than making an unjustified uniform independent conditional law for the coarse fields. One may also bound joint full bad-set event of any list of distinct disjoint components by Q^{sum sizes}; overlapping events cost their UNION only, never multiplicity. This is an annealed rooted bad-set norm, not signed connected polymer coefficient activities: unconditional event estimates do not bound an arbitrary logarithm of a conditional retained density.

### Local void projection with controlled finite flag expansion

A further useful consequence (proposed independently by native coarse_clusters107) is to retain exact local event projectors instead of ignoring their complement. For any finite deterministic window T let X=X_T and define P_r=Σ_{j=0}^r (−1)^j Σ_{S⊆T,|S|=j}1_{all S rough}. Pointwise P_r=Σ_{j=0}^r (−1)^j binom(X,j). For X=0 this equals one; for X≥1 it equals (−1)^r binom(X−1,r), by Pascal's identity (with binomial zero outside range). Consequently |1_{X=0}−P_r|≤binom(X,r+1): for X≥r+1, binom(X−1,r)=(r+1)/X binom(X,r+1), and otherwise both error terms vanish. From the all-set bound,

    Eβ |1_{X_T=0}−P_r| ≤ R' binom(|T|,r+1) Q^(r+1).       (4a)

The same inequality holds for absolute original polynomial marked error after multiplying its comass coefficient weight, or auxiliary mixed marked error by (5) below. For |T|=polyβ, fixed δ, any desired N^−A precision after any FIXED polynomial physical summation/normalization price is achieved by choosing fixed r sufficiently large; for moving δ with βδ²/logβ→∞, choose r≈C_A δ^−2. The finite projector expansion preserves the original joint source and signed denominator, without falsely truncating the all-volume bad complement. Equation (4a) is an annealed local probability/projector identity; it supplies no bounds on normalized sector logarithms or their denominators.

## 3. Actual complete auxiliary Majorana source extension, including retained coordinates

Use the original normalized kernel (3),(5) of averaged_compact_block.md (6344e448...), with all intermediate retained gauges at their own true normalized K, not a direct nonlinear replacement. At fixed full gauge history, introduce Grassmann Gaussian noises ξ_j=χ_j−3^{-1/2}Q_jχ_{j−1}, χ_0=λ. The change has unit triangular Berezin Jacobian and implements the stated normalized kernels. Each Q_j (actual rooted 81-site parallel average, seam signs included) is a coisometry, so ||Q_j||≤1 and preserves the project charge form. Let r=3^{-1/2}, P_{j,i}=Q_j…Q_{i+1}, P_{i,i}=I. Then at every history exactly

    χ_j=r^j P_{j,0}λ+Σ_{i=1}^j r^{j−i} P_{j,i} ξ_i.

Each ξ_i has charge covariance with operator norm 1/3; the Gaussian integrations are independent in the Grassmann algebra (not a probability measure). For arbitrary finite total depth d, let χ=(χ_0,...,χ_d) in the orthogonal direct sum of site-counting ℓ² spaces. Write χ=Aλ+Bξ. Uniformly in the history and d,

    ||A||²≤Σ_{j≥0}r^{2j}=3/2,
    ||B||≤Σ_{k≥0}r^k=(1−r)^−1,
    ||G_noise||=||B diag((1/3)C_i^−1) B^T||≤C_g=(1/3)(1−r)^−2.

For B, the norm across levels follows by scalar discrete convolution: the k-th lower diagonal maps each level to at most one other level by an operator of norm≤r^k, hence its direct-sum operator norm≤r^k. Sum the finite diagonals. For complex matrices transpose has the same singular norm as the matrix. Actual original Berezin orientation sign/covariance is the one in (3); in absolute bounds an overall sign is immaterial. No division by any matrix at a physical kernel.

Take an ordered monomial of 2k arbitrary normalized complex row tests f_i on the **whole joint stack**, including any original fine source and any auxiliary retained spinor. They may depend measurably on the full gauge history as long as their ℓ² row norms are bounded. All gauge dependence including curvature and gauge covariant transport is retained. At fixed gauge history expand each f_i(χ) into its fine part f_iA λ plus noise part f_iB ξ. For any even number 2ℓ of noise legs, the normalized Gaussian expectation is its signed Pfaffian of the picked covariance, with all collision contacts included; odd leaves vanish. Its absolute value is ≤ C_g^ℓ Π ||f_i|| over these noise rows: indeed |Pf(S)|²=|det S| and for S=F G_noise F^T, the exterior-power Cauchy–Schwarz/Hadamard bound gives |det S|≤||G_noise||^(2ℓ) Π||f_i||². The remaining 2(k−ℓ) fine legs have absolute undivided Berezin value ≤F_{k−ℓ} (3/2)^(k−ℓ) times their own row-norm product, using original complementary comass (zero if oversaturated). Therefore in the original action with the normalized gauge kernel(s), field by field after the full Gaussian integrations and original fine Berezin,

    e^{-βE}|numerator(f_1…f_{2k})|
      ≤ M_s ∏||f_i|| Σ_{ℓ=0}^k binom(2k,2ℓ) C_g^ℓ (3β/(2c))^{k−ℓ}
      ≤ M_s ∏||f_i|| [√(3β/(2c))+√C_g]^{2k}.                    (5)

For k−ℓ exceeding the original degree the term is zero; (5) remains valid up to every actual auxiliary degree. The inequality is fieldwise before gauge integration, not a bound on the signed conditional inverse or on a product of quenched Wick estimates. It includes arbitrary ordered repeated/coincident tests with actual Grassmann zeros and Wick contacts. The normalized K of every later gauge level integrates to one, so any outer event depending on the original and FIRST retained levels, or nonnegative bounded extra gauge spectator, preserves (2)–(4) after (5). In particular for an arbitrary first-block rough set S and total degree 2k, its actual normalized **absolute** marked coefficient (with outer gauge integration) is ≤

    R' Q^{|S|} [√(3β/(2c))+√C_g]^{2k} B_src,

where B_src is the total coefficient-weighted product-of-row-norm sum of a chosen decomposition; source coefficients may depend on gauges with uniform bound. The same bound with the occupancy/animal right sides applies to these marked numerators. For individual monomials or a norm with total decomposable ℓ¹ payload, this controls all degrees simultaneously if each degree 2k is weighted by [√(3β/(2c))+√C_g]^{-2k}. For a fixed physical set of source tests with standard polynomial cutoff rescalings one may retain the rescaling in B_src; superpolynomial rare-component errors pay every FIXED polynomial price, not arbitrary growing physical renormalization. With contact-subtracted sources at a single final level, actual kernel (5) removes the noise part and improves the row factor to r^d, not claimed for physical mixed contact prescriptions. No assumption of fine gap at tuned mass.

## Exact scope / remaining estimate

The old W5 bare positive stabilized theorem (Issue #143) had a different fine law; it is not imported as this proof. This is original signed Wilson–Majorana, with actual bare strict negative subpole, normalized 81-path K and same-history retained Gaussian. This applies to arbitrary growing collections of rough plaquettes and all auxiliary degree-weighted source monomials, including original mass and fixed local stress/current marks. It does not automatically propagate (1) to the next *interacting* normalized coarse marginal (no RP claim), nor does it control the fixed-V denominator or an all-source connected conditional logarithm. The neutral force/force noncontact H3 response at physical h,p~a, tuned mass, graded D10 and full rotation remain unproved. All source coefficients and limits kept separate. No new G or score.
