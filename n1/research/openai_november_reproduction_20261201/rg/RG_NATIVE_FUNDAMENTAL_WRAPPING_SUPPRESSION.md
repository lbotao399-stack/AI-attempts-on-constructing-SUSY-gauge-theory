# Fundamental Wilson suppression of closed wrapping center flux

Continue RG_NATIVE_CENTER_SECTOR_OBSTRUCTIONS and RG_NATIVE_PURE_WILSON_CENTER_NONCLOSURE. The earlier conditional center fiber estimate for wrapping flux needed a comparison with the projective-unconstrained partition. Here one instead works on actual fundamental fields under the full pure Wilson law at \(\beta=4\log N\); no center-fiber or flat-exterior normalization enters. This does not identify the strict-strip augmented Pfaffian/tag donor with this law.

## An actual connected component of fundamental negative plaquettes

On an actual fundamental field define \(b_p=\operatorname{sgn}(\mathrm{ReTr}U_p/2)\), with a fixed convention on ties. On the event \(\mathcal W=\{db=1,\ [b]\ne0\}\), the plaquettes with \(b_p=-1\) form a closed dual two-cycle modulo 2. Edge-connected components are each closed (all plaquettes through an edge belong to the same component), and at least one component has nonzero class. Pair that component against a nonzero coordinate two-cycle: closedness forces odd intersection with all \(N^2\) disjoint translated representatives in that orientation. The component has area at least \(N^2\). Closure and class do not change if the field is replaced by another center lift. **The action argument chooses the original fundamental representative**, not a projective preferred representative. In particular each plaquette of the original component has fundamental Wilson excess \(1-\mathrm{ReTr}U_p/2\ge1\), without any lower bound on \(|\mathrm{ReTr}U_p/2|\).

Choose any connected \(k\)-subset of this component, \(1\le k\le N^2\), e.g. the first \(k\) vertices of a contiguous rooted tree exploration. A single step across a shared dual edge moves bounded unit lattice distances, so if \(2k+8\le N\) a connected patch can be placed strictly inside an integer block of width \(b=2k+8\); lift a spanning tree to the periodic cover and enclose it, then translate the block. The bound on the width is conservative. The exact original fundamental action on the chosen patch \(S_{\mathcal P}\) obeys \(S_{\mathcal P}\ge k\). No projection onto individual plaquette independent laws is involved.

## Direct full gauge bound and explicit admissible sequence

For the actual pure Wilson law \(\mu_\beta\), the site-reflection doubling proof in RG_NATIVE_PURE_WILSON_CENTER_NONCLOSURE also applies to \(f=\exp(\beta S_{\mathcal P})\). Disjoint copies' total excess is no larger than the full Wilson excess even at coefficient 1. With \(M\) the largest power of two satisfying \(bM\le N\),
\[
 \mu_\beta(S_{\mathcal P}\ge k) \le
 \exp\{-\beta k + (2b)^4[3+4\log(24\pi^3\beta^{3/2})]\}.
\]
This works for even and odd periods with the original pure gauge reflection. A connected size-\(k\) subset has at most \(6N^4\,20^{2k-2}\) canonical depth-first codes (see RG_NATIVE_EXACT_CENTER_FIBER), giving the finite bound
\[
 \mu_\beta(\mathcal W)
 \ \le\ 6N^4\,20^{2k-2}
 \exp\{-\beta k + (2b)^4[3+4\log(24\pi^3\beta^{3/2})]\}.
\]
Its informative regime is asymptotic. For \(\beta\ge e\), the bracket is \(\le53\log \beta\) since \(\pi<4\), \(24\pi^3<2^{11}\), \(\log 2<1\). Also \((2b)^4\le 160000k^4\) for \(k\ge1\). Set \(k=\lfloor(\beta/\log\beta)^{1/3}/400\rfloor\). Eventually \(k\ge8,\ \beta\ge96,\ 2k+8\le N\). The block-size penalty is then \(\le\beta k/4\), since \(4\cdot53\cdot160000<400^3\). The code count log is \(\le\beta+6k+2\le\beta k/4\) since \(N^4=e^\beta\). Hence
\[
 \mu_{4\log N}(\mathcal W) \le e^{-\beta k/2}
 \le \exp[-c\,\beta^{4/3}/(\log\beta)^{1/3}]
\]
for a fixed positive \(c\) and all sufficiently large \(N\). This is superpolynomial suppression in \(N\); it is not a bound \(e^{-cN^2\log N}\) and it is not asserted to be numerically sharp at N36. Compared with global positive normalization of a projective theory, no relative normalization or independent-face hypothesis is needed to obtain this pure gauge result.

## Which strict-strip transfer would suffice

Let \(\mu_{\rm ref}\) include any genuinely normalized reference conditional for auxiliary seeds on the same pure Wilson gauge field. If an actual normalized positive tester law \(\Lambda\) has \(L=d\Lambda/d\mu_{\rm ref}\), applying Hölder to the global wrapping event directly yields \(\Lambda(\mathcal W)\le \|L\|_p \exp[-c\beta^{4/3}/(q(\log\beta)^{1/3})]\), \(q=p/(p-1)\). It also suffices that the actual gauge-marginal relative entropy is \(o(\beta^{4/3}/(\log\beta)^{1/3})\), by binary relative entropy. This scale is less stringent than the pure-to-native transfer for *nonclosure*, which only has a polynomial pure-gauge rate. Neither likelihood nor entropy bound is supplied for the actual strict-strip Pfaffian/tag laws or global swap testers. Compact positive mass tilts' bounded extra penalties remain distinct from the untilted extensive gauge comparison. A nontrivial pure Wilson wrapping estimate does not close any B08 proof gate.

The 97,395 exact replay checks test connected patch enclosure and face count, depth-first coding count constants, explicit optimizing-scale arithmetic, and the mod-two parallel slice lower bound on toy closed nontrivial sheets. This is not a gauge Monte Carlo result.

## Local Pfaffian comparison avoids an unnecessary \(\log\beta\) loss, but does not remove flags

There is one useful native conditional estimate independent of the pure-gauge bound. Suppose two *admitted* actual strict-strip fields at the same fixed exterior give \(A_0,A_1\), uniform \(\operatorname{Re}A_i\succeq cH_i>0\), and the donor heat diagonal \(\operatorname{Tr}(P_xH_i^{-1}P_x)\le C\). Suppose \(\Delta=A_1-A_0=P_\Omega\Delta P_\Omega\) on the actual primitive update's full dependency halo \(\Omega\), and use the true oriented endpoint Pfaffians. Linear matrix interpolation \(A_s=A_0+s\Delta\) need not represent any physical intermediate field, but \(\operatorname{Re}A_s\succeq cH_s\) with \(H_s=(1-s)H_0+sH_1\). Operator inverse convexity gives \(H_s^{-1}\preceq(1-s)H_0^{-1}+sH_1^{-1}\); this follows directly from the quadratic-form variational formula for the inverse. Factoring \(A_s^{-1}=H_s^{-1/2}K_s H_s^{-1/2}\) yields \(\|K_s\|\le c^{-1}\), so
\[
 \|P_\Omega A_s^{-1}P_\Omega\|_1\le c^{-1}\operatorname{Tr}(P_\Omega H_s^{-1}P_\Omega)\le c^{-1}C|\Omega|.
\]
Integrate the real determinant logarithm and use the Pfaffian square:
\[
 \big|\log(|p(A_1)|/|p(A_0)|)\big|\le C|\Omega|\|\Delta\|/(2c).
\]
Only the endpoint physical orientations are used. Thus, if all other conditional density factors are fixed or also have bounded log oscillation \(K_{\rm loc}\), the two conditional measures (before/after inserting the positive absolute Pf likelihood) have likelihood ratio between \(\exp[\pm(C|\Omega|\sup\|\Delta\|/(2c)+K_{\rm loc})]\) on their **same admitted support**. No \(|\Omega|\log\beta\) cost from the smallest singular value is required. It does not compare with the unrestricted conditional law when support flags cut the fiber; moreover a finite-range dressed halo can have volume growing with \(L,\beta\). A global reflection comparison via cutting the entire Pf precision would charge its cut support even at the first doubling, not a bounded patch. These two obstructions still stand between the pure Wilson estimate above and the true normalized strict-strip tester. No numerical bound for that global comparison is implied.
