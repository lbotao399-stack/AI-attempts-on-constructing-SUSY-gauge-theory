# Local segment holonomy compression without filling a large inherited loop

This addresses a specific gap in the proof-only parent path witness used in C. It is an exact group-word calculation plus a real weak remainder estimate. It does not assert that the actual fine predictor has already supplied the required segment factorization or that every added coarse guard is present.

## 1. Parent path is not freely homotopic to a shortest route

Let each coordinate of the lattice parent map be the piecewise constant map to its odd-ratio cell. The image of a unit oriented edge is a coarse oriented unit edge or an identity. Hence the image of an elementary plaquette is either a backtracking word or one elementary coarse plaquette, with its original orientation. The map therefore sends a word already expressed in rooted elementary plaquette holonomies and open paths to a word of the same grammar. It does not preserve a link product by merely replacing a long path with a shortest route: passage around a cell corner can produce many repeated coarse plaquettes even if the projected vertex set has bounded diameter.

Split an actual fine path of length l into consecutive segments of length at most L. The projected vertices of each segment lie in a box of bounded side (at most three coarse sites in each coordinate), on a common nonwinding lift. In this box choose one deterministic spanning tree, rooted at the segment start; let T_z be its path transport to z. Replace the projected segment path from a to b by its canonical tree route. For each traversed oriented edge (x,y) of the projected segment, insert the exact based loop
\[
     H_{xy}=T_x U_{xy}T_y^{-1}.
\]
Then its actual ordered holonomy is exactly the ordered product of the H factors followed by T_b. A bounded box has finitely many edges. Each loop H is contractible in that cubical box and admits a finite factorization into conjugates of elementary oriented plaquette holonomies, with a fixed bound on the number and lengths of those conjugating paths. One constructive proof uses coordinate paths to the root and commuting successively the coordinate moves inside the box; each commute inserts an elementary plaquette conjugate, and cancellation of inverse edges removes the remaining path. This uses no commutation of nonabelian group elements themselves: the conjugated plaquette word is kept in its resulting order.

Consequently the concatenated projected path admits an exact product representation
\[
     W(p)=\left(\prod_{j=1}^{m} K_j P_j^{\epsilon_j}K_j^{-1}\right) W(p_*),
\]
where p_* is the concatenation of the bounded canonical segment routes, of length O(1+l/L), m≤C l, P_j are elementary coarse plaquettes in the bounded individual segment boxes, and K_j follow the compressed earlier segment routes plus a bounded route in the relevant segment box. The identity follows by moving each local factor to the left across the preceding canonical segment transport, which conjugates it exactly. The K_j lengths are O(1+l/L). The actual support of this identity is contained in the union of the projected segment boxes and their edges, not a disk filling a possibly macroscopic closed inherited path.

## 2. Exact real first-order loop correction with uniform long multiplicity

On the common good domain of these plaquette boxes assume the original coarse chord bound ||P−I||≤Ct_s. Every conjugate above is unitary for the actual real fields. Write V_j=I+B_j with ||B_j||≤Ct_s, no smallness assumption on the sum of these norms. Exact multiplication gives
\[
 \prod_{j=1}^m V_j=I+\sum_j B_j+
 \sum_{i<j} B_iB_j\prod_{k>j}V_k .
\]
The order of the products is the inherited order. This follows by expanding according to the first two nonidentity choices; thus the final norm of the discarded terms is at most C m² t_s² on every real good argument, using unitarity, not an exponential-in-length complex estimate. The same estimate through any fixed number R of normalized real link derivatives has an additional fixed polynomial in 1+l, the support distance and t_s-normalized direction bounds: a derivative of an elementary P−I still contains at least one factor t_s; derivatives of its conjugating coefficient or a unitary remainder product insert the specified left link velocities at their original positions, costing at most polynomially many choices for fixed R. The two distinguished B factors retain their two t_s factors even if differentiated, since their normalized direction derivative is O(t_s) on a fixed local box. No division by an old holonomy or inverse Pfaffian occurs. With t_s=g_s S_s this is g_s² times a fixed scale polynomial and a fixed length polynomial. Multiplying by the exact final compressed route preserves covariance of an open transport; for a closed original word it preserves its based transformation at the root. The first-degree correction needs at most one actual plaquette deviation attached by an O(1+l/L) conjugating route, so the number of retained variable slots stays bounded. Long multiplicity is a polynomial cost, which the two-rate estimate can pay from the still unused portion of its inherited exponential.

This addresses the important failure of the claim that mere graph compression preserves a large inherited holonomy. One should retain its signed first-order local loop insertions, not erase them. It also avoids a quadratic-area fill of the entire inherited word.

## 3. Exact source binding still necessary

The calculation concerns the projection of an already registered path. Applying it to the original local primitive requires the actual source/predictor factorization: each new fine-link or spin transport after integration has its original coarse-parent endpoint transformation law and its actual analytic normalized row with the true selected local path/guard records. The local correction comparing such row to the projected path must be included; projection of path geometry alone is not a comparison of link matrices or stationary means.

The individual bounded coarse boxes used above must lie inside the admitted common path/guard support, or their exact mask differences must be assigned to the original supplying flags with spare cover/length and ordinary branch bound. Original Local §2(3) and Fixed integration §4(5) include parent anchor and full guards of remote tests, and the original nonnested indicator differences pass through the union; nevertheless those estimates do not explicitly enumerate every extra box of this construction. A literal existing guard radius/thickening verification is still required. If such a box is not admitted, a new unsupported good-domain condition must not be imposed.

Under these source and guard conditions, the inherited component of the direct witness in the two-rate C proof can be chosen without any large root-loop fill or weighted zero-read estimate. Only the genuinely new primitive kernel/dependency paths and their local gauge jets need the already specified local path supplier/finite derivatives. This is a strict structural reduction of that remaining task, not a proof of C or a physical coefficient. No score.
