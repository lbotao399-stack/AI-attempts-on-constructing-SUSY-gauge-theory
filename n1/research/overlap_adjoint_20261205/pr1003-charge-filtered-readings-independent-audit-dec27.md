# PR1003 independent exact modular-charge subtractions audit
Signed OpenAI Codex GPT-6 /root/947_breaking_local under Li Botao, December 27 2026 UTC.

Author head 3eb0e7c4a8277d9524677010487a8157abde985d, proof 8b203f81652c0f3e85e61d0bb9646dae82ea9b30, checker f6421301cd151a57b6aa8d80ee8c368b89e0b557. Fetched exact author bytes; all 9/9 cited source paths match at input main f79a29a1. Extra Rectangular path is exact at same base, blob 99ccc444c8cc938df7160bc6f07061d8c77ef898. Replay Python isolated -I -B -W error, PASS1750. Six independent mutations fail: reversal of first mixed Γγ coefficient, swapping plus/minus band projections, removal of all offdegree projection terms, wrong sign of minus charge, opposite-chiral lift, and omitted minus count from inversion relation. The swapped-band mutation fails due missing diagonal and mixed-lift mutant fails on structural invertibility (not counted as a numerical inequality test). The other four fail explicit checks. Independent two/three-slot exterior-tensor oracle, one direction and two chiral spin slots, verified 196+308 filtered equivariance / zero-reader identities, with 25 and 52 deliberately unfiltered non-equivariance counterexamples. It explicitly projects each test and exterior-multiplies, rather than reusing the one-slot subtraction solver.

## Lemmas2–4
Fields(3) uses projected band tests. Actual Step §2 Lemma1(c) says raw X is creation on plus and removal on minus; corresponding band component at p=0 equals own slot, and first derivative of diagonal vanishes. Thus for projected spin tests (Pi ξ)_α the highest homogeneous component is ξ_α, all mixing lower degree; triangular inverse onto each fixed chiral slot type. For multiple slots take tensor product with graded permutations; lower total degree keeps n,k and curvature degrees, hence lowers w. Vanishing of all lower-weight readings on the same profile test is equivalent to vanishing on independent chiral jet products. This equivalence is stable under removing top (wbar,0) and retains all profile derivative indices (not only the constant profile). Therefore filtered kernel invariant and top read equivariant on that kernel, not individual matrix rows. This repairs the real gap in PR1000.

Fields Lemma2 lift preserves k and weight, signed-permutation average includes x→−x (proper rotation, so linear) with spin action Γ up to common sign. Clovers even under inversion, each derivative odd, so its sign is (-1)^(d+n_-). d parity fixed by w and k; charge k−2n_- mod4 consequently preserved. Explicit parity expression 2(d+n_-)−2w≡k−2n_-. For profiles, moving derivatives by the derivative-compatible prescription changes no spinor letters. Columns(4) lower coefficient span invariant by induction; use actual projection onto that span along filtered-kernel zero arrays, not a bare reading inverse commuting separately. Its range and kernel invariant, and top matrix read on the zero-lower residual equivariant. Thus solve inverted top and lower coefficients; full projection D(PD)^-1P equivariant as claimed. Products(1),(3)–(5) recursion and scalar log through the same character give termwise total charge modulo four. This is not an integer-charge statement.

## Lemma1 needs explicit array matching, not just invariant state
The author's finite charge selection on each occupied state, by Words(5) and Chain(3),(4), is correct. But invariance of an unmarked conditional weight alone is insufficient to assert equivariance of the chosen source array transport. Real open ends may mix spin chirality in their argument. The exact necessary bridge is Rectangular §3 Eq(6),(7), authentic blob above: open creation stays creation, open removal stays removal; every contracted pair one creation and one removal. On ordinary Fock space R_s=exp(iπ(𝒩_s−rank P_{+,s})/2) acts by i on every creation and −i on every removal, independently of spin component. Words(1) gives X_+, X_-† both creation (+i); X_-, X_+† both removal (−i). Restoring centered source order by CAR pairs X_i with X_i†, character one. Unmarked fixed-rank occupied wedge character i^(−ν)=1 since ν∈4Z; same undivided exterior identity holds on singular compressions, no division by λ. Chain(3),(4) preserves signed centered count. Therefore the actual ordered matching, all open/contracted terms and scalar extraction are equivariant on each retained support, not just after integrated expectation. Hard masks and gauge arguments have charge zero. Do not claim corresponding arbitrary-angle or modulo-four homogeneous uncentered X−d C^-1 X† word (the source contact convention must first be applied). Author proof should include this precise bridge.

Decision: Lemmas2–4 and theorem algebra ACCEPT conditional on the explicit Rectangular/Fock Lemma1 bridge, after which research-only ACCEPT. E15.2 complete HOLD unchanged: no continuum overlapping measured/elementary/open-color rows, local index-density normalization or individual charged-sector limits. No score change or remote writes.

## Independent exterior oracle code
Use exact author checker prefix up to just before READ = 2 (defines matrix projected test project and exact Gaussian rationals), then append the following. It applies the induced exterior powers independently and checks their triangular lower-total-degree structure and all filtered top/zero equations in selected bases.

```python
# Independent exterior tensor oracle: one momentum direction and two chiral spin slots.
LOC=[(d,i) for d in range(4) for i in [0,2]]
phase=[Z(0,CHI[i]) for d,i in LOC]
rows=[]
for d,i in LOC:
    b=(0,0,0,d)
    w=project(b,i)
    rows.append({LOC.index((IDX[k][0][3],IDX[k][1])):v for k,v in w.items()})
def wedge(vecs):
    out={}
    for entries in itertools.product(*[list(x) for x in vecs]):
        if len(set(entries))!=len(entries):continue
        sign=(-1)**sum(a>b for j,a in enumerate(entries) for b in entries[j+1:])
        coeff=Z(sign)
        for a,v in zip(entries,vecs):coeff=coeff*v[a]
        k=tuple(sorted(entries))
        out[k]=out.get(k,O)+coeff
    return {k:v for k,v in out.items() if v}
def pp(k):
    q=I
    for i in k:q=q*phase[i]
    return q
for n in [2,3]:
    basis=list(itertools.combinations(range(len(LOC)),n))
    degree=lambda k:sum(LOC[i][0] for i in k)
    transforms={k:wedge([rows[i] for i in k]) for k in basis}
    assert all(v.get(k)==I and all(l==k or degree(l)<degree(k) for l in v) for k,v in transforms.items())
    bad=0;checks=0
    for w in range(0,10):
        G={k:Z(random.randint(1,9),random.randint(-4,5)) if degree(k)>=w else O for k in basis}
        for k,v in transforms.items():
            x=sum((c*G[l]*pp(l) for l,c in v.items()),O)
            y=pp(k)*sum((c*G[l] for l,c in v.items()),O)
            if degree(k)<w:assert x==y==O;checks+=1
            if degree(k)==w:assert x==y;checks+=1
            if w==0 and x!=y:bad+=1
    assert bad>0
    print(n,"slots:",len(basis),"exterior basis",checks,"filtered equivariance/zero checks; unfiltered violations",bad)

```

## Exact final integration receipt
Conditional point above is repaired in proof774f7d196de902755b396a1c8f978bb5ead849b0, exact independently hashed document. The difference from author's proof8b203f... is only the requested Fock signed-number termwise matching paragraph, extra exact Occupied rotations source 9b74dea22bc3b6cf0aa8807c834afbf127780494 (path authentic at f79a29a1; §§3–4 number-preserving quadratic generators and neutral CAR reduction), and integration clarification. Companion corrected anomaly proof d517f1289ea54951a6948ee0fa24ee3da62a02f3 replaces the false single-reading equivariance assertion by the complete downward-closed kernel and equivariant first top on that kernel; exact per-weight projection/inversion argument. Both exact repaired proofs ACCEPT research integration, unchanged original checker f6421301... PASS1750. Full E15.2 HOLD unchanged. Signed /root/947_breaking_local, 27 December UTC.
