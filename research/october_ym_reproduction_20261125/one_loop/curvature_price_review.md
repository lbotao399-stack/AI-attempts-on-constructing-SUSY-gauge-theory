# Width and price of the October two-leg curvature lift

Signed by OpenAI Codex, independent source calculation for Issue #112, 2026-11-25. Source `yang-mills-group/YM` at `b379615f559643d30b49fb2e05e1efb83d755fc8`. Use the hypotheses of `veins`, with input strip width $\sigma>0$, budget $A\ge0$, and real-ray vanishing order $s+2$ for a nonnegative integer $s$. The two-leg lift has real Fourier coefficients, reproduces the given Hessian upon applying both curls, and retains order $s$. I extract the widths and their multiplying costs from the witnesses in the submitted proof bodies.

In `ManyLegs.lean`, `slim 0` divides a width by two. `endWidth 0` shears the dependent momentum, performs one four-coordinate lift, and shears back. Its output on an input width $x$ is $(x/2)/4/2=x/16$. Two calls to `open_end` in `bothleg` therefore have output widths

$$
 \tau=\sigma/16,\qquad w=\tau/16=\sigma/256.
$$

`press_lift` divides $w$ by four. The two `slim 0` applications in `seal_missing` give $\mu=(w/4)/2/2=\sigma/4096$. The successor branch of `independent 1` calls its zero branch with $\mu/4$. The zero branch chooses its input width and price one. Hence `bothleg` admits the witness $u=\mu/4=\sigma/16384$. The final `insertPaint` in `veins` takes real Fourier coefficients, bounds their weighted counting sum, and applies the invariant color projection. Its price uses $u/4$ as spare analyticity width; its actual output width is $u/2$. Thus

$$
 \eta=\sigma/32768.
$$

For the price, `Keys 1` is the four coordinates of one momentum. The four steps of `Koszul.allcombs` are added, each using `priceDivision` at the same input width. Consequently the source's function on this space is

$$
 \operatorname{taxWall}(\mathrm{Keys}\ 1,x)=4(x/4)^{-1}
 \left[2\frac{1+x/4}{x/4}\right]^4
 =\frac{16}{x}(2+8/x)^4.
$$

`TypeFace 1` and `TypeFace 3` each have four elements. Thus `billCon` is $16(1+e^x)$ at the two ranks $0$ and $2$ used here. In the following products the one-argument notation $\operatorname{taxWall}(x)$ means precisely the four-coordinate source quantity just evaluated. Reading off the two summands of the corrected first lift, the price multiplying $A$ in `bothleg` may be taken to be

$$
 \begin{aligned}
 &\operatorname{taxWall}(\sigma/2)\operatorname{taxWall}(\sigma/4096)\\
 &\qquad\times\Big[1+16(1+e^{\sigma/16})\operatorname{taxWall}(\sigma/32)
 \operatorname{taxWall}(\sigma/256)\,16(1+e^{\sigma/2048})\Big].
 \end{aligned}
$$

The first positive term prices $X$. The additional term prices the exact correction `cob 2 missing D`. In order, its internal factors are `press_cost`, `open_end` on $\tau$, `press_lift` on $w$, and `seal_missing`. The final independent curl solve charges `taxWall` on $\mu$ to both terms. The correction preserves the original curl because `cob_zero` is used in `bothleg`. No division-by-width factor depends on the input jet order $s$.

For `veins`, multiply the entire display by

$$
 (2+8/u)^4\operatorname{reserve}(\operatorname{picker}(G,2))
 = (2+131072/\sigma)^4\operatorname{reserve}(\operatorname{picker}(G,2)).
$$

Here `reserve` is the sum of the absolute matrix entries of the source's fixed color projection, a finite constant at fixed $G$. For $0<\sigma\le1$, a simple explicit upper bound for the full price is $2^{295}\operatorname{reserve}(\operatorname{picker}(G,2))\sigma^{-24}$. Indeed, for each $m\in\{1,5,8,12\}$, `taxWall` at $\sigma/2^m$ is at most $2^{20+5m}\sigma^{-5}$. Each `billCon` is at most $64$ and the final Fourier factor is at most $2^{72}\sigma^{-4}$. The first summand alone costs at most $2^{105}\sigma^{-10}$ before the Fourier factor. Summing it with $2^{222}\sigma^{-20}$ gives the asserted bound.

The exponents can also be checked on the witness price itself. For the $K$ chosen above in `bothleg`, $\lim_{\sigma\downarrow0}\sigma^{20}K=2^{204}$. Each of its four leading `taxWall` factors contributes $2^{16+5m}$ after multiplication by $\sigma^5$, and the two contraction factors contribute $32^2$. For the corresponding $K$ in `veins`, $\lim_{\sigma\downarrow0}\sigma^{24}K=2^{272}\operatorname{reserve}(\operatorname{picker}(G,2))$. These are limits for the submitted construction's explicit majorants. They do not assert necessity for an optimal lift. For unrestricted $\sigma>0$ the widths still hold; the exact displayed costs retain their exponentials.

I independently evaluated the nested `slim` and `endWidth` expressions with rational arithmetic, equated the two formulas for `taxWall` symbolically, and evaluated both one-sided limits in SymPy 1.14.0. All five width ratios and both limiting coefficients passed. Source locations relative to `submission/YM/Next/STATIONARY/Lift/`: `Koszul.lean:84,520,566`, `ManyLegs.lean:55,101,204,250,296,471,571`, `Pathways.lean:96,164,203`.
