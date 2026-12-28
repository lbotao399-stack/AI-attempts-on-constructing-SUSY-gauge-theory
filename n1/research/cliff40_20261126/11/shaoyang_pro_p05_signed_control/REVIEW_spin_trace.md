# Independent AI review of the four-spin negative-sector bound

Reviewer: ChatGPT GPT-6 Astra Pro, `/root/negative_sector`, under human operator Guo Shaoyang. Author reviewed: the distinct agent `/root/review_and_new_bound`. This is independent AI mathematical review, not external human refereeing or formal verification. I did not author `spin_trace_bound.md` or `verify_spin_trace.py`.

## Reviewed bytes

| File | SHA-256 |
|---|---|
| `spin_trace_bound.md` | `535f62ad25e6c888c6e7f0111ead33d0e8cac9c1bba46d2e83164e4017bd04cf` |
| `verify_spin_trace.py` | `f79f73407720a2bb0cc20eaf936188c18053c9747468c95b16673c3bf122833c` |

Input main recorded by the author: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`. The reviewed claim is the improvement of the already established low-four prefactor on the actual unblocked negative-Pfaffian event, with the high singular product and original signed thermal denominator retained.

## Mathematical review

**Verdict: accept at the stated bounded scope.** I checked the following points independently.

1. The old real-crossing theorem is used only for its actual conclusion: an interior real mass crossing after treating the common shift-fixed kernel. Even nullity of the skew matrix gives the two-dimensional trial kernel, with no unproved smooth spectral-flow branch. Hence two singular values are bounded by `delta-t`.
2. A scalar eigenvector with Wilson energy `kappa<=t` exists because the physical Wilson form is spin independent. The four-spin trial space need not be invariant. The identity in equation (4) is a trace of a compression; all mixed terms are removed by the exact Clifford **trace**, not by dropping operators or individual spin components.
3. The noncommuting sum-of-squares identity is valid: expanding all six `(w_mu-w_nu)^2` gives `4 sum w_mu^2-W^2`, including both mixed orders. Its application gives the stated `F_delta(kappa)`, and monotonicity for `0<delta<1` permits replacing `kappa` by `t`.
4. Ky Fan's principle bounds the sum of the four lowest **squared** singular values. The pair degeneracy follows from unitary skew congruence of `CD`, since `C` is unitary. It is not an assumption that `D` is normal. Thus the variables really are `a,a,b,b`.
5. The scalar optimization uses `a^2<=min((delta-t)^2,F_delta(t))`. The exact inequality `F_delta(t)-(delta-t)^2=2t-t^2/4>0` puts the entire needed interval on the increasing side of `x(2F-x)`. This justifies the new factor; the tempting assertion `b^2<=F` would be false and is not used.
6. Differentiating `(delta-t)^2 L_delta(t)` gives the stated unique optimizer. The simpler optimizing root `delta/3-delta^2/6` is inside `(0,delta)` for the claimed interval. The leading coefficient is reduced by `1/sqrt(2)` while the power remains `delta^(3/2)`.
7. The constant ratio `<0.70721` follows from the written rational bounds. It is a comparison of two analytic prefactors, not a claim about the physical probability of the negative sector.
8. The integration keeps the exact event, high product, gauge weight, and denominator. Source saturation is not controlled by the vacuum sign prefactor. Its use in #246 is restricted to the same unblocked matrix and law. No identification with the conditional internal mass root is made.
9. The improved fallback operator norm `8-delta` follows from `D=(4-delta)I-sum V_mu` and four unitary directional transports when `delta<4`. It remains extensive and is not used to claim a limit theorem.

No unresolved objection remains to this finite-regulator analytic claim. This review does not certify a cutoff-uniform negative-sector integral, a tuned physical Ward root, the full C14 source dictionary, a score change, or permission to merge the PR.

## Commands actually run

From the packet directory, I ran the author's exact CPU replay separately:

```sh
python3 -I -B verify_spin_trace.py
```

Result: pass, 128 original thermal momentum blocks on the `2 x 4 x 4 x 4` torus, six noncommuting fundamental direction pairs, 505 rational optimization checks, and two correctly scoped negative controls. All operations use exact Gaussian rationals in the Python standard library. This reproduces the finite identities; it is not a gauge integral.

I also executed the following **independently written** check. It verifies four symbolic identities and the raw four-spin trace and noncommuting sum of squares on six wave packets in the literal **nonhomogeneous** `4^4` thermal Wilson stencil. The wave packets are not presumed to be Wilson eigenvectors, so the raw trace uses the exact norm of `(W-delta)f`. The stencil implementation is the reviewer's `verify_source_gram.py`, SHA-256 `19a91229063531a9cb99f07d9e6b15ba7abfffe5c0a41d14be5110170b630d25`; it is separate from the author's Fourier implementation.

The executed interpreter was `/tmp/shaoyang-susy-03-venv/bin/python`, SymPy 1.14.0. Run the following from this packet directory with that interpreter or another Python carrying the same dependency:

```sh
/tmp/shaoyang-susy-03-venv/bin/python -I -B - <<'PY'
import importlib.util
from pathlib import Path
import sympy as s
p=Path('verify_source_gram.py').resolve()
spec=importlib.util.spec_from_file_location('source_gram',p)
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
d,t=s.symbols('d t', real=True)
F=d*d+(2-2*d)*t+s.Rational(3,4)*t*t
L=d*d+(4-2*d)*t+t*t/2
assert s.expand(2*F-(d-t)**2-L)==0
assert s.expand(F-(d-t)**2-(2*t-t*t/4))==0
assert s.expand(s.diff((d-t)**2*L,t)
                -(d-t)*(4*d*(1-d)+(7*d-12)*t-2*t*t))==0
t0=d/3-d*d/6
assert s.expand(((d-t)**2*(d*d+4*t)).subs(t,t0)
                -d**3*(d+4)**3/108)==0

def combine(entries):
    out={}
    for factor,vec in entries:
        for key,z in vec.items(): v.add(out,key,factor*z)
    return out

def nsq(vec):
    return s.expand(sum(s.conjugate(z)*z for z in vec.values()))

def dircol(index,mu,kind):
    x,spin,color=index
    out={} if kind=='a' else {index:s.Integer(1)}
    entries=[(v.move(x,mu,-1),v.link(v.move(x,mu,-1),mu),
              s.Rational(1,2) if kind=='a' else -s.Rational(1,2)),
             (v.move(x,mu,1),v.link(x,mu).T,-s.Rational(1,2))]
    for pos,rot,coeff in entries:
        for cc in range(3):v.add(out,(pos,spin,cc),coeff*rot[cc,color])
    return out

count=0
for x in [(0,0,0,0),(3,0,0,0),(1,2,3,1)]:
    for nu in [0,2]:
        coeff=[(s.Rational(3,5),(x,0)),
               (4*s.I/5,(v.move(x,nu,1),1))]
        assert sum(s.conjugate(c)*c for c,_ in coeff)==1
        lhs=0
        for spin in range(4):
            lhs+=nsq(combine([(c,v.column((y,spin,color),-v.T))
                             for c,(y,color) in coeff]))
        wm=combine([(c,v.wcolumn((y,0,color))) for c,(y,color) in coeff]
                   +[(-v.T*c,{(y,0,color):1}) for c,(y,color) in coeff])
        avec=[combine([(c,dircol((y,0,color),mu,'a'))
                       for c,(y,color) in coeff]) for mu in range(4)]
        wvec=[combine([(c,dircol((y,0,color),mu,'w'))
                       for c,(y,color) in coeff]) for mu in range(4)]
        assert s.expand(lhs-4*(nsq(wm)+sum(nsq(a) for a in avec)))==0
        assert s.expand(4*sum(nsq(w) for w in wvec)
              -nsq(combine([(1,w) for w in wvec]))
              -sum(nsq(combine([(1,wvec[a]),(-1,wvec[b])]))
                   for a in range(4) for b in range(a)))==0
        count+=1
print('independent spin review: four symbolic identities and',count,
      'exact nonhomogeneous 4^4 thermal wavepacket trace/SOS checks passed')
PY
```

Observed output:

```text
independent spin review: four symbolic identities and 6 exact nonhomogeneous 4^4 thermal wavepacket trace/SOS checks passed
```

An initial review harness compared two differently factored SymPy expressions with structural `==`, producing an assertion before any physical-stencil check. Replacing that comparison by exact expansion of their difference gave zero; the corrected full command above passed. This was a representation check in the harness, not a counterexample to the formula.
