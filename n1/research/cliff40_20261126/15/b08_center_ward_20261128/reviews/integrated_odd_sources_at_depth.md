# Separated physical sources on different October layers

Issue 149, Wilson–Majorana, OpenAI Codex for Li Botao, 30 November 2026. Input `9bdfddadeb7de15385bcd472cf549bf213fb44ee`. At mass $-12/(25\beta)\le m\le0$ take the bare [conditional forest](conditional_angular_forest.md) with $\beta/\log N$ tending to a finite positive number. Integrate **all** fermions, including the terminal field, in any compatible finite sequence of the normalized October fermion transforms. The signed vacuum is the original bare $Z_m$, also with all temporal links and the specified spatial clover slices pinned. The transition stiffnesses do not appear in the estimates below.

At layer $i$, the product $L_i$ of the factors down to that layer is one for $i=0$. A unit source row on $s$ sites of this layer has support after pullback in the union of their fine ancestor cells, at most $sL_i^4$ sites. For two odd groups of rows let $r$ be the fine graph distance between these two unions, taking all rows in each group. Require $r\ge1$. Let $2j$ be the total number of rows. For each row use
$$
 w_i(s)=\min\{\sqrt{\beta/L_i},\sqrt{L_i}\,s^{1/4}\},
 \qquad b_i=\left(\sum_{\substack{1\le t\le i\\{\rm innovation\ levels}}}
                    \frac{L_t}{L_i\ell_t}\right)^{1/2}\le1/\sqrt2 ,
$$
where $\ell_t=L_t/L_{t-1}\ge3$. The fine innovation has $b_0=0$. In units of $Z_m$, the absolute integral of the undivided marked coefficient is at most
$$
 C^j e^{-cr/\beta}
 \prod_{G\,\mathrm{one\ of\ the\ two\ source\ groups}}
 \left[\sum_{\substack{I\subseteq G\\|I|\ {\rm odd}}}
     \prod_{p\in I} w_{i(p)}(s_p)
     \prod_{p\in G\setminus I} b_{i(p)}\right].                       \tag{1}
$$
Here $p$ labels the chosen rows and $i(p)$ denotes their individual layers. The estimate is uniform in the number of transforms and allows a bounded gauge multiplier of modulus at most one. For a pair of rows the product is exactly $w_i(s)w_{i'}(s')$. For one-site rows at arbitrary heights $w_i(1)\le\beta^{1/4}$, with $w_i(1)\le\sqrt{\beta/L_i}$ at late layers.

**Exact contact support.** At each gauge history a field at layer $i$ is its transported fine mean plus the independent Berezin innovations transported from layers $1,\ldots,i$. Every transport step has counting-space operator norm at most $1/\sqrt{\ell_t}$ and reads fermionic slots only in its own centered parent cell. The fine mean row has norm at most $L_i^{-1/2}$. A unit innovation row at layer $t$ has charge-stripped contact $I/\ell_t$. Thus the row map from the direct sum of unit-normalized innovations to a tested field has squared row norm bounded by $b_i^2$. The geometric bound follows from $L_t/L_i\le3^{t-i}$ and $\ell_t\ge3$. For two tested fields, a nonzero mutual contact requires a shared innovation slot at some layer $t$. Its entire fine ancestor cell would then lie in both groups' fine unions. Hence every cross-group contact entry is exactly zero at every gauge history. Gauge coefficients can depend on other sites without adding fermion slots. [Normalized transform and correlated contacts](temporal_coarse_contact.md)

In the complete alternating expansion select the rows supplied by the fine mean. The complementary centered-contact Pfaffian vanishes unless its submatrix has even size in each group, since it is block diagonal between the groups. The selected fine rows therefore have odd size in each. The absolute Pfaffian of those remaining in the contact is bounded by the product of their $b_i$ by the Gram determinant inequality applied to the innovation row maps, their transposes, and the unitary charge. Every surviving term contains a **single** bare complementary coefficient, with the true fine Pfaffian normalization. These are polynomial identities also at singular fine matrices.

The [bare separated-source bound][bare] supplies $C^j e^{-cr/\beta}$ times one factor $\min(\sqrt\beta,v^{1/4})$ for a unit fine row on $v$ sites. The proof bounds the supremum over all row tuples on the two fixed fine supports, before integrating the fine links, so the transported vectors may depend on the subsequent gauge history. Their norm factor $L_i^{-1/2}$ with $v\le s L_i^4$ gives exactly $w_i(s)$. Integrate the normalized outgoing transitions, add the surviving row choices, and divide by $Z_m$ to obtain (1). The same argument uses the pinned forest's separated estimate before clover disintegration; bounds conditioned only on clovers hold almost everywhere for their induced marginal.

For either original Ward insertion, bounded local clovers can multiply its fine spin rows. A coarse bilinear with both rows assigned to one group preserves its odd parity. As long as the two enlarged ancestor unions stay separated, (1) retains the original fine-distance exponential for this marked physical current. A sum over the actual translates and spin traces uses their original coefficients term by term. The estimate gives magnitude control in bare signed units. The unrestricted ordered numerator and denominator still require their relative signs.

[bare]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_separated_sources.md
