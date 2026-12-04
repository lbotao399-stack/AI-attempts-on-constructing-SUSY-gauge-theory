# The short-clock test and the signed numerator on matched period-42 fields

Wilson–Majorana B08.3.3, [issue 107][issue], input [bbd6eed0][input]. At $N=42$ use the three archived [parents][parents] numbered 0, 2, 3, each with seven absolute-Pfaffian RHMC proposals at each sea mass $m=\pm1/2592$. Each measurement uses the same valence mass and the six origins $0,7,14,21,28,35$. The paired seeds are the same across masses. Each mass accepted respectively 0, 4 and 4 proposals. The [six complete cluster receipts][data] include $36$ origin measurements, their ordered planes at all $42$ lags and unfiltered direct Ward rows. There were four direct spin solves and four plane solves per origin.

For each field average its six source origins. For a pair take the two factors on their respective fields. The following enclosures use either all six ordered distinct pairs with equal weights, or nine equal-weight pairs with replacement. $W$ is the full-source Wronskian, $P$ the numerator and $\widehat\delta$ the denominator in the representative one-history normalization. In the signed vacuum the corresponding normalized determinants are $P/Z_N^2,\widehat\delta/Z_N^2$.

| Mass | Pair sampling | $10^{18}W(14)$ | $10^{18}P(14)$ | $10^{18}\widehat\delta(14)$ |
|---|---|---:|---:|---:|
| $-1/2592$ | Distinct | $[2229010,2229544]$ | $[363868,363932]$ | $[1141897,1142023]$ |
| $-1/2592$ | With replacement | $[1105249,1105788]$ | $[-14349,-14284]$ | $[207647,207774]$ |
| $1/2592$ | Distinct | $[2198012,2198509]$ | $[359732,359791]$ | $[1127207,1127323]$ |
| $1/2592$ | With replacement | $[1092749,1093250]$ | $[-12912,-12852]$ | $[208159,208276]$ |

For the six distinct pairs, the early $U(j)=W(j)/(21-j)$ has $10^6U(5)/U(4)$ in $[114332,114334]$ at negative mass and $[114151,114153]$ at positive mass. Both clear the finite numerical threshold $1/11$ in the [analytic test][strip]. For the nine pairs, $10^{18}W(4)$ lies in $[-2114445287469,-2114444771353]$ and $[-2101667629273,-2101667146406]$ respectively. Both violate physical positivity.

Every nonnegative mixture of the six symmetrized field pairs violates physical positivity at one or more of the clocks $7,17,19$. For each pair form
$$
 \frac{W(7)+2^{16}W(17)+2^{19}W(19)}{1+2^{16}+2^{19}} .
$$
Compute each ordered $W(j)$ as $-2[p_+(j)\partial p_-(j)+p_-(j)\partial p_+(j)]$, with full electric plus magnetic rows $p_\pm$ and the native centered difference $\partial$. The maximum upper endpoint of this statistic over the six pairs is strictly below $-15450/10^{18}$ and $-15364/10^{18}$ at negative and positive mass respectively. A convex mixture has the same upper bound. The gauge-integrated physical Wronskians at these clocks are positive by their [positive-gap expansion][pair]. Hence some Wronskian of every mixture misses the physical value by more than the stated magnitude.

The enclosures refer to the saved representatives. For parent 0 the two descendant files have identical link bytes to the input. Replacing the eight-byte big-endian stored plaquette at byte offset 20 by the descendant's checksum changes the parent SHA-256 from c9fff08366b2b3ef2ca53ab48eccb28ed5dca5fe90442530955f450763c73d95 to b8afaf31cfb1ba802b6548205f159ceae85f7b8ea873a7e552c40b40761fe829, the digest of both outputs. The link payload digest is da431120dd52ffcd148dd72c05c530d43a6cc467370c2abe37678f9a160f73e2. Thus the parent-0 fundamental-lift defect probability bound $303/10^{28}$ carries over. The other two parents at each mass require their own comparison. All measured spatial Wilson floors exceed $1/100$, giving positive Pfaffian orientation on the representatives at both masses by continuation to positive mass. The sampling error under the original signed vacuum is open.

Li Botao, human operator. OpenAI Codex ran the simulations and derived the three-clock separation. Internal OpenAI Codex AI reviewer scope_review independently replayed the direct and split rows, the six-pair separation, and the parent-0 payload comparison. [Exact interval replay][check]

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bbd6eed0788afefab3b4a2bd42dc1a7285d3b7ec
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[data]: ward_matched_clocks42.json.xz
[check]: check_ward_matched_large_clocks.py
[parents]: rhmc_ward_continued_fields.md
[strip]: ward_clock_strip.md
[pair]: physical_ward_secant_variance.md
