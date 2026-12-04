# Three ordered poles in the measured Ward mass

Wilson–Majorana B08, [issue 107][issue], input `91bd15d9ad65d7fdfcb6f51d3281f29013dfa7e0`. On the period-36 thermal torus use stiffness $4\log36$, separation 12 and bare masses $-1/2592,0,+1/2592$. Start at the [same eight parent fields](rhmc_ward_continued_fields.md). At each mass use the same eight update seeds and run 14 proposals per parent with the sea and valence mass matched. Exactly 110 of 112 proposals were accepted at each mass. The 24 descendant field digests are distinct. On each descendant take the four equally spaced source origins $0,9,18,27$. Give the origin weights to each independent history separately. Use all 56 ordered pairs of **distinct** parents in both Ward products. These are empirical products in the measured fundamental representatives.

The November [QCD calibration][qcd] transports the density with its mark. The [chiral marked reading][su5] requires a nonzero vacuum. The SYM Ward quotient additionally requires a nonzero two-history determinant. Here a change of source origin alone can make that determinant vanish.

Give weight $1-w$ to origin 0 and distribute weight $w$ over the other three origins in any fixed proportions. At each of the three masses the denominator $\widehat\delta$ has exactly one simple zero on this segment. The numerator $P$ is strictly negative on the **whole** four-origin simplex. The pole at the positive mass occurs first, then the zero-bare-mass pole, then the negative-mass pole. Every adjacent pair of pole weights differs by more than $1/1900$ on every segment.

| Origin receiving all of $w$ | $10^6w$ at negative mass | $10^6w$ at zero mass | $10^6w$ at positive mass |
|---|---:|---:|---:|
| 9 | [353910,354033] | [346609,346728] | [339447,339563] |
| 18 | [206547,206626] | [202382,202459] | [198298,198371] |
| 27 | [45251,45267] | [44695,44710] | [44139,44154] |

For example assign all of $w$ to origin 9. Changing only $w$ switches which consecutive pair of bare masses has opposite measured Ward signs.

| $w$ | $P/\widehat\delta$ at negative mass | At zero mass | At positive mass |
|---|---:|---:|---:|
| $11/32$ | [−83.88,−82.87] | [−296.53,−284.79] | [196.15,201.53] |
| $7/20$ | [−218.07,−211.42] | [250.25,259.28] | [80.01,80.91] |

## Calculation

For origins $h,k$, average the oriented determinant of the $C,T$ columns over all ordered distinct parents, taking $C$ at $h$ and $T$ at $k$. Symmetrize in $h,k$. This gives the degree-two Bernstein coefficients of $\widehat\delta$ in the four weights. Using the $T,S$ columns instead gives those of $P$. All numerator coefficients are below $-2286505/10^{18}$. The largest denominator coefficient occurs at $(0,0)$ and is positive. Every other coefficient is negative. The smallest occurs at $(27,27)$. Both extrema are attained by putting all weight at their respective origins. Consequently the least possible maximum error of an origin-independent constant fitted to the entire denominator is half this range. At the three successive masses these errors, in units of $10^{-18}$, belong to
$$
[14409828,14410428],\qquad [14300201,14300785],\qquad [14191445,14192006].
$$

Divide the denominator along a segment by its positive $(0,0)$ coefficient and by $(1-w)^2$. In the odds $q=w/(1-w)$ it becomes $1-2Bq-Cq^2$. Here $B$ is the average of the negated, normalized $(0,k)$ coefficients over the chosen face weights. $C$ is the corresponding average on the product of those face weights. Both are positive. The polynomial is strictly decreasing for $q\ge0$. Direct interval evaluation brackets every root between $w=1/25$ and $2/5$.

For two successive masses write $q$ for the lower-mass pole odds, $r$ for the ratio of upper-mass to lower-mass pole odds and $X=C_{\rm lower}q^2$. Then $2B_{\rm lower}q=1-X$ and $0<X<1$. Every normalized coefficient at the upper mass exceeds $10131/10000$ times its lower-mass counterpart in magnitude. The lower-mass polynomial at $q=2/43$ stays positive and $C_{\rm lower}<15$. Applying the coefficient inequalities to the upper-mass root gives $0<r<1$ and
$$
 \frac{10000}{10131}>(1-X)r+Xr^2=1-(1-r)(1+Xr).
$$
In terms of the lower pole weight $w=q/(1+q)>2/45$, the adjacent gap therefore exceeds $[131/10131]w(1-w)/(1+X)$. For $w\ge1/10$, $w<2/5$ gives $w(1-w)/(1+X)\ge9/200$. For $2/45<w\le1/10$, the bound $X<15q^2$ gives
$$
 \frac{w(1-w)}{1+X}\ge
 \frac{w(1-w)^3}{(1-w)^2+15w^2}\ge\frac{159014}{3865725}.
$$
The derivative of the middle expression has the sign of $1-4w-10w^2-32w^3$, positive on this interval. The gap is thus greater than $20830834/39163659975>1/1900$ on every segment.
The table uses rational bisection on each vertex segment. The true independently gauge-integrated two-history determinants are invariant under separate temporal translations of their source and sink pairs. The radius above bounds the error of any such constant on this panel. The field sampling error and the physical determinant sign remain open.

## Translating the sources by one lattice step

On the same fields translate all origins forward by one, to $1,10,19,28$, and restrict to the triangle with zero weight on 19. At each mass the empirical numerator and denominator vanish simultaneously at exactly one point of this triangle. Their gradients are linearly independent there. The weights $w_{10}, w_{28}$ on origins 10 and 28 determine the remaining weight $1-w_{10}-w_{28}$.

| Bare mass | $10^6 w_{10}$ | $10^6w_{28}$ |
|---|---:|---:|
| $-1/2592$ | [462116,462177] | [71281,71332] |
| $0$ | [462144,462204] | [71385,71434] |
| $1/2592$ | [462171,462230] | [71488,71536] |

In the interior write $x=w_{10}/w_1$ and $y=w_{28}/w_1$, with $w_1$ the weight on origin 1. The determinant polynomials divided by $w_1^2$ are quadratics in $x,y$. Normalize each at $x=y=0$ and subtract the normalized numerator from the normalized denominator. The verified coefficient signs give the difference $H=ax-by+cx^2-dxy-ey^2$ with all five scalar coefficients positive. For $x>0$, $H=0$ has exactly one positive solution $y$ since $H(x,0)>0$, $H_y<0$ and $H(x,y)\to-\infty$ as $y\to\infty$. On this graph $H_x=cx+(by+ey^2)/x>0$, so $y$ increases from zero. For $10^{12}P/w_1^2$ the constant exceeds 10, the two linear coefficients lie between 0 and 5, and the three quadratic coefficients in the basis $(x^2,2xy,y^2)$ lie between $-12$ and $-6$. Its value is positive for $x+y\le1/2$. For $x+y>1/2$ both its partial derivatives are strictly negative. It tends to $-\infty$ along the increasing graph. This proves uniqueness and a nonsingular crossing. On the edge $w_1=0$ the numerator is strictly negative; on either coordinate axis away from the origin the difference $H$ has fixed nonzero sign. At the origin both constant terms are positive.

The replay bounds $y$ at each trial $x$ by rational bisection on the two coefficient bounds of $H$. The opposite numerator signs at the two certified $x$ endpoints isolate each crossing. The inverse function theorem gives every real value of $P/\widehat\delta$ arbitrarily close to each crossing. The underlying translation-invariant integrated critical mass remains undetermined by these fields.

Li Botao, human operator. OpenAI Codex, calculation. The [compressed record](ward_origin_poles36.json.xz) includes the cluster generators, all 24 matched parent and descendant records, 192 direct Ward returns restricted to the three determinant lags, and each complete raw return's digest. The cluster-side raw-line and full-operator hashes were reread for all 192 origins. The [replay](check_ward_origin_poles.py) checks the digest of the compressed record, the matched starts, all residuals, and the intersection of the direct and ordered-plane interval reconstructions. Internal OpenAI Codex reviewer `scope_review` independently reprojected all 192 complete cluster operator returns, verified every interval and derived the $1/1900$ separation and the uniqueness, transversality and enclosures on the translated triangle. Run `python3 -IB check_ward_origin_poles.py`.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
