# Adversarial review of the finite contact client

OpenAI Codex `/root/gf2` performed this separate same-model AI check for issue #1655, human operator Renko6626. I compared the code with [#907 F, equations (14)–(21)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L93-L397), [the source convention at independent volume](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/independent_volume/sources.md#L27-L41), [the paired expansion (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/overlap_clover_bands_dec23.md#L38-L87), and the previous `actual_pf_client` at `e3e62d0e2ee696eaca6c353433b8f178c23ff52a`.

**Finding.** I found no sign, power of $a$, or mass-derivative error in the finite recursion under its hypotheses. A caller using the ordinary spectral lists must change the source sign before feeding them to the field-order callback. The finite algebra leaves the spectral and gauge-measure estimates open.

## What the code actually reads

* `Inverse` uses the port color form with nonzero entries $P_{02}=P_{20}=1$ and $P_{11}=-1$. In a 12-slot block I get increasing pairs $(0,5),(1,4),(2,3),(6,11),(7,10),(8,9)$ with signs $-,+,-,+,-,+$. Each partner reverses the sign, so $C^2=-1$. The inverse here is $-C$ and never involves $D_m^{-1}$. Use congruence of the charge and pull back **all** rows when changing color frame.
* In `Physical` and `Vary`, put $F=uV$, $O=vW$, $X=FC^{-1}$ and $A_m=CD_m$. The code's force is $XA_m=FD_m$. Its contact is $X(XA_m)^T=FD_m C^{-1}F^T$, with ordinary transpose. `physical` takes arbitrary scales. The #907 specialization requires the $a^2$ in each prescribed covector and $u=a^{-1/2}$, $v=a^{1/2}$, giving factors $a^{3/2},a^{5/2},a^3,a^4$ for force, ordinary row, contact and mixed pair. `minor_physical` only cancels the reciprocal dilations. It preserves the profile weights.
* `Contacts`, `Moving` and `Normal` peel the **last** equation, prepend a surviving row and alternate over deletions by position. On removal of equation $k$ with $i<k$ the field factor is $-(-1)^{k-i-1} H_{ki}$. This matches the negative contact in the source exponential since converting degrees $b$ and $b-2$ has opposite signs. On a mixed pair with the $j$-th ordinary row the field factor is $-(-1)^{j-1}M_{kj}$. The initial fuel equals the number of equations and each branch removes at least one. `lastDet` is the explicit cofactor recursion with first sign $(-1)^{k-1}$, hence the usual determinant in original equation order by Laplace expansion. The Lean result uses that recursion directly. The final undoing of the field sign gives $(-1)^{\binom{k}{2}}\det M\,p_m$ at balance. See [the independent variable translation](Independent.md) for the connection of the formal recursion to the odd exponential.
* Only the **remaining** ordinary count $r=l-k$ consumes field slots after cancellation. For $2n$ slots, $k>l$, $r>2n$ or odd total degree forces zero. Testing $k+l>2n$ would discard genuine corrected coefficients. For example, in two slots with $C=J$, $D=0$ and $F=O=1_2$, the four-source coefficient is $-m$.
* `Derivative` checks exact size before using the natural-number half difference. The $d$ remaining skew pairs give first coefficient $L_1-dL_0$. `dRows` changes one surviving equation or the underlying skew action. `dNormal` also varies each removed contact with its subtraction sign. `differentiated16` identifies the resulting scalar with mixed contraction of the fixed-row slopes by uniqueness. This is a mass derivative with profiles held fixed. `anywhere` in `Client` uses endpoint $A_z+(C-A)$, so its slope remains $C-A$ even when $z\ne0$.
* `Covers` in `Kernel` counts **literal zero rows**. For $r\ge0$, the sufficient conditions are $q>r$ for the constant and $q>r+2$ for the first coefficient. In arbitrary coordinates a further basis argument is needed. For invertible $B$ use $(A,C)\mapsto(B^TAB,B^TCB)$, $X\mapsto XB^{-T}$, $O\mapsto OB$. The mixed and contact forms stay fixed, the force picks up $B$, and top coefficients scale by $\det B$. A basis starting with kernel vectors thus gives the zero rows. This argument is external to `Covers`. After general congruence, avoid assuming the new charge still squares to $-1$.
* `port_field` in `PinnedContact` uses `insertRows put false` on the actual finite declaration slice, including the positive coupling and all slots. `port_orientation` fixes the empty reading at $m=1$ on $(2n)^4$ sites. The premise $S^T K=KS$ suffices for the skew calculation. It alone does not construct $S$ from a link field or enforce admissibility or the AP seams. Likewise `Reading.odd` presupposes zero vacuum. It neither classifies a twist nor proves its integrated first coefficient positive. Saturated constants and normalized odd responses remain distinct.

## Spectral interface hazard

`split_lists` in `Bands` needs $g(b,T)$ summing to **field-order** `ordinary A T` for every row list $T$. For $2s$ remaining rows multiply the printed source atom (2) by $(-1)^s$. Equivalently, use the determinant of the already $a^{1/2}$-scaled rows against the selected columns, with the complementary product and $\det Q$, and no further dilation or sign. At $A=J$ and $O=1_2$ the field pair is $+1$ and the source pair is $-1$. Feeding (2) directly would fail the sum premise. Group equal selected multisets before passing the finite set. All-zero lists and the empty list are low at a nonnegative threshold. A list containing both a kernel pair and a value above threshold is discarded as a whole.

`high_column` gives $aP/w+aQ/t$ once supplied with nonnegative squared weights per singular **direction**, including multiplicity, and the two norm bounds. For a row $v^T$ use $|v^T u_j|^2$ for unit singular vectors $u_j$, so the projected vector is $\bar v$. The estimates on that projection, the grouped spectral construction and measurability, the absolute exterior norm and the exceptional-set integral of #907 (20)–(21) remain separate obligations.

## Exact tests

I reran `python3 -I -B contact_checks.py` using Python 3.12.14 and SymPy 1.14.0. Direct exterior multiplication agreed with complementary minors and mixed determinants on all 4,096 masks over $\mathbb Q[i][m,h]$ with $h=\sqrt a$. At kernel sizes $0,2,4,6$ the four counts of nonzero polynomials were $172,110,100,95$. The $q=2$ controls isolate first coefficients $-4h^8/5,+4h^8/5,-4h^{16}/5$ from the action, force and subtraction respectively. Freezing both moving ingredients loses the last two. Omitting the contact gives zero in the last test and reversing its sign gives $+4h^{16}/5$.

The $N=2$ cut uses four AP signs on the adjoint shifts, so the third color sees **periodic** phases on every axis. The zero and single-$\pi$ modes supply two real spin quartets. Their eight-slot charge intertwines the real-basis full charge. The sign at $m=1$ of the 46 spectator quartets is $(-1)^{46}=1$ because the $\text{spin}\times\text{color}$ shuffle is even and the real site-color basis change acts four times. On a spectator of squared singular value $x$, the four spin eigenvalues in conjugate pairs give determinant $(m^2+(1-m^2)x)^2$. The polynomial square root for all spectators is fixed by the sign at $1$. This justifies the common spectator multiplier for the supported profiles. **The test profiles have support only in the active subspace.** On this corrected flat connection the clovers and hence both #907 tag types vanish. The nonzero tests use freely chosen profiles, so they cannot imply nonzero clover or polar readings. The $q=0,2,6$ cases are algebraic fixtures.

The shipped diagnostic has three equation profiles and can remove at most one equation pair. I tested a fourth independent equation row to expose a genuine double contact. On the all-equation mask the two-contact term $\operatorname{Pf}(H)p_m$ equals
$$
 (i-1)h^{12}
 \begin{cases}
 (m^2+4)^3/125 & q=0,\\
 m^2(m^2+4)/5 & q=2,\\
 m^4 & q=4 .
 \end{cases}
$$
It is nonzero in each polynomial ring, while the full coefficient vanishes. I checked every one of the $3\cdot512$ masks both against the full reversed recursion and against a separate product-rule slope. That slope differentiates the complementary minor with rows fixed, adds each one-row replacement, and propagates through both terms for each contact. All matched. The numbers of nonzero polynomials were $76,70,68$ and of nonzero first coefficients $25,64,17$. The extra check reuses the diagnostic's elementary exterior and complementary-minor routines. Here is the exact invocation from this directory.

```sh
python3 -I -B - <<'PY'
import runpy
from functools import lru_cache
t = runpy.run_path("contact_checks.py")
s, I, Cinv = t["s"], t["identity"], t["Ci"]
pol, ext, sig, zero = (t[k] for k in ("pol","exterior","reversal","zero"))
word, coeff, h, m = (t[k] for k in ("word","coeff","h","m"))
W = s.kronecker_product(s.Matrix([[4, 2], [-2, 4]])/5, s.eye(2))
X = s.Matrix([[1,s.I,1,0],[0,1,1,0],[0,1,0,1],[1,0,0,0]])*I[:4,:]
Y = I[:5,:]
Y[0,3] = 2
Y[2,1] = s.I
assert X.rank()==4
for q,D in ((0,s.diag(W,W)),(2,s.diag(0,0,1,1,W)),(4,s.diag(0,0,0,0,1,1,1,1))):
    raw = ext(D,X,Y,correction=0)
    direct = ext(D,X,Y)
    H = pol(h**6*X*(D+m*(I-D))*Cinv*X.T)
    M = pol(h**8*X*Cinv*Y.T)
    @lru_cache(None)
    def normal(xs,keep,os):
        if not xs:
            return sig(len(keep)+len(os))*coeff(raw,4,keep,os)
        x, tail = xs[0], xs[1:]
        r = normal(tail,(x,)+keep,os)
        for j,y in enumerate(tail):
            r -= (-1)**j*H[x][y]*normal(tail[:j]+tail[j+1:],keep,os)
        return r
    @lru_cache(None)
    def mixed(xs,os):
        if not xs:
            return sig(len(os))*coeff(raw,4,(),os)
        return sum(((-1)**(j+1)*M[xs[0]][y]*mixed(xs[1:],os[:j]+os[j+1:])
                    for j,y in enumerate(os)),zero)
    F0 = pol(h**3*X*D)
    dF = pol(h**3*X*(I-D))
    O0 = pol(h**5*Y)
    A = pol(t["C"]*(D + m*(I-D)))
    U = t["ordinary"]
    def d0(poly): return poly.diff(t["mass"]).evaluate(t["mass"],0)
    def val(poly): return poly.evaluate(t["mass"],0)
    @lru_cache(None)
    def slope(xs,keep,os):
        if not xs:
            T = tuple(F0[i] for i in keep) + tuple(O0[i] for i in os)
            rawfield = U(A,T,tuple(range(len(T))))
            r = d0(rawfield)
            for j,i in enumerate(keep):
                r += val(U(A,T[:j]+(dF[i],)+T[j+1:],tuple(range(len(T)))))
            assert r == d0(normal((),keep,os))
            return r
        x, tail = xs[0],xs[1:]
        r = slope(tail,(x,)+keep,os)
        for j,y in enumerate(tail):
            st = tail[:j]+tail[j+1:]
            r -= (-1)**j*(d0(H[x][y])*val(normal(st,keep,os))+val(H[x][y])*slope(st,keep,os))
        return r
    nn,ns=0,0
    for b in range(512):
        xs = word(b,4)[::-1]
        os = word(b>>4,5)
        out = sig(len(xs)+len(os))*direct.get(b,zero)
        assert out == normal(xs,(),os) == mixed(xs,os)
        assert d0(out) == slope(xs,(),os)
        nn += bool(out)
        ns += bool(d0(out))
        if len(os)-len(xs)<q: assert not val(out)
        if len(os)-len(xs)+2<q: assert not d0(out)
    print(q, nn, ns)
    a,b,c,d=range(4)
    pf=H[a][b]*H[c][d]-H[a][c]*H[b][d]+H[a][d]*H[b][c]
    assert pf and raw[0] and not direct.get(15,zero)
    print(q,512,(pf*raw[0]).as_expr())
PY
```

## Lean verification boundary

I re-elaborated `Moving Contacts Normal Vary Derivative Inverse Bands Physical Client Kernel PinnedContact AllOrders Jets Concrete` with `lean -j1 -DwarningAsError=true` on 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, against the supplied objects and the pinned Mathlib. I used `#print axioms Contact1655.<name>` for the 110 source declarations matching `^theorem (\w+)` via `lean -j1 -DwarningAsError=true --stdin`. Four use no axioms, `identify` uses `Quot.sound`, and the remaining 105 use only `propext`, `Classical.choice` and `Quot.sound`. I also checked `Moving` and its five declarations alone with Lean 4.19.0, commit `6caaee842e94`. This is a separate elaboration against the supplied dependencies. The clean build from the source pins belongs to the lane replay.

`AllOrders` gives a polynomial independently of the abstract calculus. The coefficient at $k$ in a fixed-row remainder is $\sum_{j\le\min(k,d)} L_j(-1)^{k-j}\binom{d-j}{k-j}$ by binomial expansion, agreeing at $k=1$ with the product rule above. `fullP_coeff` transports it through the mixed contractions. `fullP_eval` uses skewness to identify the result with the corrected source.

The seven theorems in `Jets` and four in `Concrete` passed the same checks. `Jet` asks for a polynomial representing the function at every complex mass, with prescribed coefficient of $m$. Polynomial extensionality over the infinite field gives uniqueness. `coefficient_eq` identifies that coefficient with the moving derivative. `actual_polynomial` equates the explicit polynomial evaluated at any mass with the undivided port reading. The algebraic specialization still needs the skew intertwiner. `actual_linear` additionally requires equal counts and reciprocal scales, and `actual_odd` requires the zero vacuum premise.

I reviewed `YMHook.lean.in` at source level only. This optional hook targets the original imported `inserted false` using a site numbering and `PlaqBound matter U (1/60)`. The explicit arguments to `callback` use the pulled charge and overlap on the same slots. This hook and its full lattice imports are outside my 110-theorem audit.

## Reviewed SHA-256 values

```text
636beb5bf8688bc608caa5ab383da0489e24b42533868967e88a43636728575d  AllOrders.lean
7eb0e0eb75d3a53cab3b85b5d36d5bd6fdf0bde9f2bbf8f0b7203a1613a45552  Bands.lean
f0cf44a7c3a48f40a172387288acc79b04432427772d3a11deb0d87856abff4c  Client.lean
c61f2549c8e0aa71c852d3e474dadcd9836295fdf5c00e613fefb996374d79dd  Contacts.lean
bd84048656a4a8e734bf84cf1c2bcee4a8405ae994476d233ba76e4d5c7185f5  Derivative.lean
06efe5ca29bc53035b656c8b4817b87b9742c4c077420d7a9e12039781f517c9  Inverse.lean
6aefb8af892a75b09c2f2407febc546a7e1edcd637db9c121ab7e0a65912e33f  Kernel.lean
546b9179a97d2ddd5c44c80a48bafebc7e1430f5e23b6fc1732a8bf42753c5e1  Moving.lean
5362eaff0c7f8e7e6de51f8766f8501f95739f59cc0b7323ad8db9ae50c11cf6  Normal.lean
225edb5e72cd60ccd7fc33347857c8ed46a5b2b2dfb409af46297eebd0704e74  Physical.lean
548a55bf5a48770d6c3471b915bf775fef49479dfc7eb6f6fc60c4c7819d57ae  PinnedContact.lean
072e821aff2cfd4b60b3b4c2035b0fc27e6e83327942a76df4fc6832ad02378a  Vary.lean
283eb450bc84e99618534eb0a8b519e95521d3b0d6faf0f89c5218e0bb4d5a67  contact_checks.py
429fb2ad3128489fced27860b0d8898b3ffddd5e90056d80809e061f6f547a30  Concrete.lean
358d55455177e085b3ee7920147513244d98c0898427cb5848184c758842f66d  Jets.lean
f5befce4a136417497f8f3e9235cff24748ef9bf0ae402a8bdd6d7a810fcc7b5  YMHook.lean.in
f12d42f59b934c483e733feb48a6508909c91b9b675cda4d72d248cc4faecb79  PFSlice.lean (generated declaration input)
```
