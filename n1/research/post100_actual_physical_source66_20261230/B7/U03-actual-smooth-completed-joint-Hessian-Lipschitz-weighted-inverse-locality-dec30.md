# Actual smooth completed joint Hessian: Lipschitz conjugation and weighted inverse locality

Research contribution (b7_group). Primary November PDF blob693327be07b624cd7c98344da10f6c6bab533fbb SHA256 1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24, original (9.1)–(9.3), (9.7)–(9.9), (9.15)–(9.21), (9.31)–(9.33). Depends on 141ffb48 actual smooth real metric gap (pending exact independent peer as of freeze), ff81acbc actual compensated bond/X coefficient majorants, b3830917 actual centered frame and predictor kernel. This concerns actual current matrix on the explicit globally small smooth neighborhood of 141f, not proof that original trajectories enter it. No arbitrary real weak/rough chart or occupied graph bound.

## 1. True physical slot weights, not a Bloch approximation of nonflat field

On an admitted original finite periodic lattice choose any real function f on physical fine positions with |f(x)−f(y)|≤mu d(x,y), mu=L^-1, d the actual periodic graph metric. Use starting position for a fine positive-link slot, physical fine site for site slot, and Ly for the true coarse frame slot. Let W_s=diag exp(s f) on EACH of these counting spaces; in a rectangular matrix place its true output and input weights accordingly. The periodic metric gives the same upper bound for a lifted path segment, including winding, as its actual length; no lift needed for f itself. Let T(s)=W_s T W_s^-1 with these conventions. For real counting adjoints T^*(s)=(T(−s))^*, exactly. Work with the original M_v,M_ph,G0 of 141f (not their weighted conjugates). No bound on the global magnitude of f is needed on a finite period.

## 2. The same actual S_loc form: two tangent marks within one genuine label

Use the actual curvature/transport derivatives of 141f. We prove a relative form bound for H_loc(s)−H_loc, with constants independent of side, L and the choice of f. For a fixed complete relative label gamma of length l and anchor x (one true common translation), assign the common factor w_x=e^{s f(x)} to its unstruck position. A tangent at a marked physical site/edge e within the label is modified by w_e/w_x for the first input in H_loc[W_s a,W_s^-1 b], or its inverse for the second input. Every actual read position is at lifted distance≤C(1+l) from x. Thus the relative factors are bounded by exp(C|s| mu(1+l)), their deviations from one by C|s| mu(1+l) times the same exponential. The common anchor weight cancels because there is exactly one mark from each tangent. The translated path-label sums of two undifferentiated marked tangent entries are still bounded by counting Cauchy–Schwarz once, with the relative factors above; no volume multiplier or translation invariance of background is invoked.

For a FIRST curvature derivative the leading cancellation d1 a must not be destroyed. For a single plaquette p with own true anchor y, write the weighted linear difference as

    e^-s f(y) d1(W_s a)_p = (d1 a)_p + sum_{e inc p} sign(p,e)(e^{s(f(e)-f(y))}-1)a_e.

The error over its translated rows is bounded in l² by C |s| mu e^{C|s|mu}||a||_2, hence by C|s| ||a||_{M_v}. The same bound is valid with sign −s. The nonlinear remainder in the current first curvature derivative is an actual finite local row with coefficients O(epsilon mu) (141f), so weighting it relative to its own plaquette anchor causes a still smaller error paid by the same bound. Passing from that own anchor to common label anchor costs at most exp(C|s|mu(1+l)), and the difference is O(|s|(1+l)) times the unweighted first derivative bound. A true first transport derivative is an ordered sum of individual path hits; its weighting error at a fixed label costs the same difference factor on each hit. The nonzero background curvature multiplying such a derivative is bounded by C epsilon mu² as in141f; multiplying mu^-1 from an unscaled arbitrary tangent never loses the required norm.

Consequently the first transported-curvature derivative with an anchored relative weight has l² bound C(1+l)e^{C|s|mu(1+l)}||a||_{M_v}; its difference from the unweighted derivative has an extra C|s|(1+l) of cost. A second derivative in the two directions consists of genuine two-position products (including two hits on a single exp), so the ratio w_e/w_{e'} differs from one by at most C|s| mu(1+l)e^{C|s|mu(1+l)}. Its translated l¹ error is bounded by C|s|(1+l)^3e^{C|s|mu(1+l)} mu^-2||a||_{M_v}||b||_{M_v}. This second term always has at least one other original curvature factor in each n≥2 action monomial, whose true size epsilon mu² cancels mu^-2. For the direct plaquette scalar the current first gradient likewise has O(epsilon mu²). When the two marks are on different curvature factors, use the anchored first derivative bounds and their two-term difference expansion, with all unmarked current curvatures kept fixed. These estimates apply to H_loc[W_s a,W_s^-1 b]−H_loc[a,b]: one common translate is summed first using the original fixed-label counting pair; only then sum relative labels. The actual complete path rate sigma in (9.2) absorbs exp(C|s|mu(1+l)) and the fixed path moments for sufficiently small fixed |s| before L (mu≤1). The transported base has the same primary length norm. We obtain

    ||M_v^-1/2 (H_loc(s)−H_loc) M_v^-1/2||≤C_J |s|.

This nonflat weighted form argument preserves the signed fine difference where the actual first curvature is struck; bounding its two endpoint weights separately BEFORE summing that linear difference would introduce a false extra L.

## 3. True current bond, X and gauge completion weights

Every tangent position of current bond penalty H_pen is within its genuine containing patch D_b of diameter C_J L, including the two coarse frames and all queried fine paths. Each term of its actual two-direction coefficient kernel in ff81 therefore acquires a ratio of slot weights with difference from one ≤C_J |s|e^{C_J|s|}. The same absolute majorant of ff81, summed using the true counting overlap BEFORE norm, gives ||M_ph^-1/2(H_pen(s)−H_pen)M_ph^-1/2||≤C_J|s|, including current J'Z2. There is no need for a commutator estimate in terms of a Laplacian norm of absolute tangent entries because the bond majorant uses mu||a||_2. Similarly every actual queried fine or coarse frame argument of X lies within coarse distance C_J of its true output site. Its absolute row/column kernel bound and coarse rectangular replication in ff81 yield mu²||(X(s)−X)M_ph^-1/2||≤C_J|s|.

For the exact R_U from (9.8), assigning slot weights at actual link start and fine-site endpoints gives ||R_U(s)−R_U||_{2→2}≤C |s|mu by the single-neighbor ratio bound and bounded incidence; this holds for both signs s. Since 141f gives ||R_U G0^-1/2||≤C and mu||G0^-1/2||≤1, use G_U(s)=R_U^*(s)R_U(s)+mu² and R_U^*(s)=(R_U(−s))^* to conclude

    ||G0^-1/2 (G_U(s)−G_U) G0^-1/2||≤C_J |s|.

The real G_U is comparable to G0 by141f. Relative Neumann inversion at fixed pre-L small s gives ||G0^1/2 G_U(s)^-1 G0^1/2||≤C_J, and its difference from unweighted inverse in the same weights ≤C_J |s|. Multiplication by mu² with G0^-1/2 endpoint factors gives ||T_U(s)||≤C_J, ||T_U(s)−T_U||≤C_J|s|. Every fixed j_tail power difference follows by literal ordered telescoping; no unbounded series differentiated. Since ||R_U^*P_fine M_ph^-1/2|| bounded in141f and its conjugation error ≤C|s|mu||P_fine M_ph^-1/2||≤C|s|, the actual L_U of primary (9.9) obeys

    ||L_U(s) M_ph^-1/2||≤C_J,
    ||(L_U(s)−L_U) M_ph^-1/2||≤C_J |s|.

We have kept the current X_U of the same compensated joint frame, no new gauge completion. In the full gauge-square form, L_U^*L_U(s)=L_U(−s)^* L_U(s); telescoping and these two estimates give a relative M_ph defect O_J(|s|) for the completed gauge square.

## 4. Uniform genuine current inverse kernel and its absolute row/column price

Combine §2 and §3 for Q_U=H_joint+L_U^*L_U of141f:

    ||M_ph^-1/2 (Q_U(s)−Q_U) M_ph^-1/2||≤C_J|s|.

This is the true current Q_U on the given smooth chart. The real unweighted relative lower bound c_J/2 from141f and pre-L shrink of s provide a uniform inverse by the exact weighted resolvent/Neumann identity:

    ||M_ph^1/2 Q_U(s)^-1 M_ph^1/2||≤C'_J.

Conjugation is finite-volume exact, Q_U(s)^-1=W_s Q_U^-1 W_s^-1. Choose f(x)=mu d(x,y) for a true input slot position y. For each fixed color/component block, unit endpoint vector in a fine slot has M_ph^-1/2 norm at most mu^-1; in a coarse slot it is one. Therefore if d(x,y) is measured on original fine positions,

    ||Q_U^-1(x,y)|| ≤ C_J p_x p_y e^{−s mu d(x,y)},    p_fine=mu^-1, p_coarse=1.

The same finite-period bound holds for columns by symmetry (or choose the other anchor). The actual torus ball count is ≤C(1+r)^4 on fine positions, and coarse sites are a subset at true anchors. With rate s mu/2 one gets a crude but uniform absolute row/column sum ≤C_{J,s} L^6 (use p_x p_y≤L² and shell sum ≤C L⁴), retaining all native fine and coarse slots. A true fixed coarse root weight and the surviving input/output path reserve are explicit; no higher precision of endpoint factors asserted. No translation invariance/fictitious flat replacement used in this proof. The bound is for the actual completed joint matrix on the stated smooth chart. To turn it into the original physical tree-slice inverse one still needs the actual current gauge slice relation/true stationary representative and its corresponding coordinate estimates, not simply the flat b778 transform transported on arbitrary fields. No arbitrary measured weak or rough history, generated curved stationary occurrence, full determinant/occupied branch or score.
