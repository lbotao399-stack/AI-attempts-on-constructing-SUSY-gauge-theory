# B08.5: original holonomy bridge through cylinder localization or positive sparse Gibbs blocks

This note gives two sufficient native-weight suppliers for the AP holonomy slab. The Wilson-only lemma is already proved; the nonlocal original Pfaffian, anchor and shell are not replaced by a model. Neither supplier has been shown to hold for the full overlap weight.

## Bridge smoothing of any localized signed term

At a fixed exterior \(E\) of \(k\) pairwise nonadjacent full temporal columns, the conditional Wilson law \(G^E\) is a product over all removed links. Write \(g^E\) for the density of the \(k\) full Polyakov products with respect to product Haar. For a subset \(S\) of the removed link indices, let \(n_i(S)\) be the number of omitted link variables in column \(i\), and suppose \(\min_i n_i(S)\ge s\ge2\).

Condition on *all* variables indexed by \(S\). The omitted link variables still have their original independent Wilson conditionals, not new endpoint measures. Their centered laws are central, so the deterministic products of conditioned links and staple centers can be moved to the end in distribution, even when the omitted links are interleaved. Indeed \(AB=B(B^{-1}AB)\) for fixed \(B\), and each independent central law is invariant under the required conjugations. Different columns still have independent readouts. The previous end-density \(L^2\) sandwich therefore applies to every remaining product:
\[
 \|g^E_{S,z}-1\|_\infty\le C_k(1+\beta)^{3/2}
                e^{-c(s-2)/(1+\beta)}
\]
once the one-column right side is at most one (adjust \(C_k\) to cover the finite product; the stated bound is for this mixing regime). The bound is uniform over all assigned \(z\), no matter what Wilson probability their observed values possess. The same estimate holds for \(g^E\) with \(s=N_t\). At \(s\gg (1+\beta)\log(1+\beta)\) this gives \(g^E\ge1/2\) and
\[
 \left\|g^E_{S,z}/g^E-1\right\|_\infty\le
 C_k(1+\beta)^{3/2}e^{-c(s-2)/(1+\beta)}=:\epsilon_s .
\]
For any integrable real or complex *signed* cylinder term \(f_S\), its conditional readout expectation satisfies
\[
 \big\|\mathbb E_{G^E}[f_S\mid\mathbf P]-G^E(f_S)\big\|_{\infty}
 \le \epsilon_s\,G^E(|f_S|).
\]
This follows by integrating the density ratio against the actual \(f_S(z)\,dG^E_S(z)\); nothing requires \(f_S\) itself to be positive. It is uniform even for high temporal degree if at least \(s\) links in every column were omitted. The two bounds are on real original Wilson paths, not on an angular training proxy.

Apply to a decomposition of the original weight \(\omega=1_{\mathcal E}p_W\operatorname{Tr}W_-\) at that exterior,
\(\omega=\sum_{\ell}f_{S_\ell}+R\), with absolute \(L^1\) sum and every \(S_\ell\) omitting at least \(s\) links per column. With \(Z(E)=G^E\omega>0\), let \(d\pi^E_\mathbf P/dG^E_\mathbf P=F/Z\). Then
\[
 \|F/Z-1\|_{L^2(G^E_\mathbf P)}
 \le\epsilon_s \frac{\sum_\ell G^E|f_{S_\ell}|}{Z(E)}
       +\frac{\|R-G^E R\|_{L^2(G^E)}}{Z(E)} .
\]
The second inequality is just contractivity of conditional expectation, retaining the true original denominator. With the actual tilted exterior law, the squared \(L^2\) norm on the left averaged over exterior and tuple is exactly \(\mathscr Q_k-1\). Hence it suffices to control two distinct costs: the total normalized signed cluster price times \(\epsilon_s\), and the normalized high-support remainder. One can also bound a particular readout event \(B\) by direct \(L^1\) remainder: \(|\pi_\mathbf P^E(B)-G^E_\mathbf P(B)|\le[\epsilon_s G^E_\mathbf P(B)\sum G^E|f_{S_\ell}|+2G^E|R|]/Z\). This second route preserves the slab proportionality in its cylinder term but has an additive error, and does not yield all-scale \(d^4\) if that error only vanishes at a prescribed mesh.

## Alternative localized *positive* law supplier without a signed cluster price

At the same original exterior, suppose one can choose a further globally separated active subset \(\mathcal I\) with at least \(s\) links in every column. Condition on all other links (so all nonactive temporal factors in the holonomy products become fixed). Suppose under the **original** conditional law the active link variables factor, and each conditional density \(q_i\) obeys
\[
 \epsilon g_i\le q_i\le M g_i
\]
against its genuine one-link Wilson heatbath \(g_i\), with constants \(0<\epsilon\le1\le M\) independent of the cutoff and exteriors being used. The tilted \(q_i\) and their representation Fourier matrices need not be central or commute. Write \(q_i=\epsilon g_i+(1-\epsilon)h_i\), where \(h_i\) is a probability. For every nontrivial representation,
\[
 \|\widehat q_i\|_{\rm op}\le 1-\epsilon c/(1+\beta)
\]
because \(g_i\) is a centered central vMF law times a deterministic shift and \(\|\widehat h_i\|\le1\) by unitarity. Between their independent contributions insert the fixed representation matrices of the nonactive links: their operator norms are one. By Peter--Weyl the ordered middle product contracts zero-mean \(L^2\) by the product of the bounds even without centrality. The first and last active density still cost at most \(M C(1+\beta)^{3/4}\) each, including fixed translations. Thus the original conditional Polyakov density has pointwise distance from Haar
\[
 CM^2(1+\beta)^{3/2}e^{-c\epsilon(s-2)/(1+\beta)}
\]
per column. The \(k\)-column density factors under this conditioning. The same bound survives averaging the true frozen exteriors and nonactive variables; no conditional pure-Wilson normalization is used after this step. With \(k=4\), \(s\gtrsim N\), and uniform \(\epsilon,M\), this would already give the actual \(O(d^4)\) slab without eight columns or \(\mathscr Q_8\). If the supplier holds only on a measurable frozen-exterior event, the bound applies there, with the original event probability and an explicit untreated complement.

For example, the independence premise follows for a positive finite-range tilt whose interaction graph has uniformly bounded degree \(D\) on these link variables, and whose total conditional log-oscillation per active link is uniformly bounded. Choose greedily a joint independent set with at least \(\lfloor N_t/[2k(D+1)]\rfloor\) in each column, since at most \(D+1\) possible selections are lost from any column per chosen link. Bayes normalization of each active tilt gives \(\epsilon=e^{-C},\,M=e^C\). This explains exactly which finite-range approximation would be useful and at what step. The actual Pfaffian, hard shell indicator and globally normalized anchor are not known to have that interaction graph or a bounded true active tilt. A site gap, exponential locality of the *donor*, or single-link bounds without joint factorization do not by themselves imply this supplier. Transfer to the actual law must account for the omitted interactions and true small-body/anchor weights.
