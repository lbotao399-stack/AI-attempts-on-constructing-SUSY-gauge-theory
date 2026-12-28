# D01 finite inverse budget integrability from actual paired source

Scope: original even extent n, fixed finite cutoff, actual gauge collar and normalized vacuum law. This is finite integrability, not a uniform estimate in n or the physical low window, and not U08/U09 completion.

## Exact donors
The actual merged U02 native source modules in `n1/research/mass_gap_u02_occupied_20261228` from #1268 head 2afbd8c41622072dd88cd2cdcd740df1288c1d96 are PairRows.lean (43c2ed42bb339e658eb4f114ba43b3bbc8339caf), PositivePairs.lean (34ed6d81bdd63d49e0e4e56bfc3e0618d35d9671), ChiralPartners.lean (dfa113d92f933272c73ef77bdb9c071c1df21430), CenteredEquation.lean (4fa1b67656fc686a6f1c6c984f421085b2f0ea1b), CenteredAction.lean (0642e278b4afa0737de38f430d9871f6a1e6e04f). Native `partner u=bar u J`, J^2=-1, `Line.put` = (-sign) times centered(partner row) centered(row); `paired_nonnegative` and `value_cast` are unconditional on all ranks given actual collar and even n. Native overlap D, C=charge, T=D^-1, K=T-1 (regular only), M=K(-C). D01 NativeInverse and SpectralCharge give K odd and anti-Hermitian, native quaternion reality and transpose charge covariance give M skew and J M J^T=bar M. Here vectors are literal complex test rows, no conjugate test replacement.

## Regular determinant without invoking informal Wick
At admitted invertible D, CenteredEquation.annihilator with f=vT states original(centered C v a)=original(remove(v M) a). Move remove through the remaining centered factors by exact CenteredAction.remove_centered; it kills the empty bra. Hence recursion is usual alternating pair deletion with contraction B(v,u)=v M u^T. In particular the *field-order* centered four-row [u,u',v,v'] (operators act on bra in reverse written application order) is

p0 [B(u',u)B(v',v)-B(v,u)B(v',u')+B(v',u)B(v,u')].

No vacuum division used in recursion; p0=original(empty). Take u pure chirality sigma, u'=partner u, v opposite chirality, v'=partner v. M odd because C chirality even. Same-chirality terms zero. Partner identities imply B(v',u')=overline B(v,u) and B(v',u)=-overline B(v,u') (equivalently B(v',u)=-overline B(v,u') and partner applied twice). Thus signed product for two Lines [u,v], whose two `Line.put` factors multiply (-sigma)(-(-sigma))=-1, is exactly

pairedValue([u,v])=p0 (|B(v,u)|^2+|B(v',u)|^2).

Note that the four-row field-to-source phase is +1 and each signed centered pair has the native sign -sigma. No raw four-field positivity is asserted. If D singular, no expression in T is used: the exact same pairedValue([u,v]) remains nonnegative by PositivePairs.paired_nonnegative. This is directly the original centered source law, not a probability comparison.

## Finite original norm bound
Sum over one standard quaternion-pair representative for every opposite-chirality coordinate pair. Its partner gives the second unit row up to unit phase. Parseval on the opposite chirality subspace gives at invertible D

sum_v pairedValue([u,v]) = p0 ||M u^T||_2^2 = p0 ||u K||_2^2,

using skew M and unitary C. Since K is odd, row u and row uK are orthogonal, so for any spectral orthogonal mask E, ||u T E||^2 <= ||u||^2+||uK||^2. Consequently with zero inverse-budget read on the noninvertible sector, pointwise on the original admitted configuration,

p0 1_regular ||u T E||^2 <= p0 ||u||^2 + sum_v pairedValue([u,v]).

Multiply both sides by the original positive gaugeDensity divided by the original vacuum denominator Z. The RHS is finite sum of original undivided source polynomials, each nonnegative and measurable; centered insertions are finite source/contact operations in the literal row arguments. Under bounded measurable row u at fixed finite stage, the weighted polynomial extension is continuous in (U,u) on bounded domains, by the same collar extension used for original ordered words, and hence integrable on the supplied original Haar history. The LHS is measurable by Borel actual admitted D inverse on invertible locus, high/low/equal Borel masks and zero singular read; no measurable eigenframe or positive conditional probabilities needed. Thus the actual weighted inverse budget is finite. The conclusion is only fixed-cutoff finiteness; number of pair representatives grows with volume and no uniform local source estimate follows. Quantitative low-to-zero U09 and actual B/T discrepancy still separate.
