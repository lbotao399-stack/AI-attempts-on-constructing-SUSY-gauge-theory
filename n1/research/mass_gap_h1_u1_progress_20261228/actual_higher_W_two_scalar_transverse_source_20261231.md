# One active q + W spin3/2 and two chiral scalar bottoms: finite higher plateau source
Dec31. Further selected one-active/three-ordinary leaf, independent of last even69 closure, using same actual lower scalar pair scheme and actual chiral-bottom triple scalar source only for shared Rφφ derivatives. No global E15 or stress/current-tagged higher closure.

Let ordinary W+_(βγδ) unique (3/2,0), charge+1, weight7/2, and two O∈{φ,barφ} even charge2 weight3. Active q charge−1 yields scalar allowed; opposite chirality forbidden. Actual local Full Ward singleton q_alpha W=O_(αβγδ)+v ε_(α(β) U_(γδ)) from prior exact W note, O spin2 (2,0), U literal derivative R spin1 (1,0), v actual coefficient not measured. Full active 4-label scalar b degree≤4.5+3.5+3+3−12=2, no positive field. Proper active+W+scalar contacts can output V3 charged field K at degree0 (number charge2 forbidden), then actual lower G pair with remaining scalar; these contributions are INCLUDED in actual b via compact plateau. No claim K vanishes. Active+two even scalar proper contact odd weight2.5 absent. All singleton/partial moments in literal actual source scheme including previous Rφφ local derivative convention.

At active plateau p0=0, b_(α;βγδ) is actual covariant local polynomial in two independent ordinary momenta p_y,p_z (p_W=−p_y−p_z), degree≤2. q spin1/2⊗W spin3/2=(2,0)⊕(1,0). Degree≤2 tensor polynomials of two vector momenta contain no (2,0): one vector spin(1/2,1/2), two vectors left spin≤1. Only possible (1,0) is selfdual part of p_y∧p_z, unique (the same-vector wedge zero). No constant or linear has spin1, selfdual wedge quadratic. Hence full spin2 numerical residual identically zero by proper covariance, no Oφφ local scalar correction admissible at this degree. If the two ordinary scalar spectators are identical type (both φ or both barφ), their literal even exchange requires symmetric b in y,z, but unique selfdual wedge is antisymmetric; hence full b exactly zero for these configurations, regardless actual proper K and U coefficient. This is a genuine direct high-contact vanishing by covariance/charge/collision dimension, not inference from separated conservation alone.

For mixed φ and barφ, there is exactly one eligible q-varying scalar φ; q φ=Λ+, q barφ=0. The only available local scalar correction W+ Λ+ barφ (weights3.5+3.5+3−8=2) has tensor (3/2,0)⊗(1/2,0)=(2,0)⊕(1,0), degree2 permitted unique selfdual wedge, same actual spin1 contraction. Its ordinary ordered scalar coefficient enters q plateau with sign + or − from whether active q passes existing W odd; set it equal to negative that signed actual b, with actual tensor ordering and parity/reflection. There is no other q-scalar input in the roster giving this correction except literal W position permutation (q on even V3 produces Λ or current J/Λ, never W; q on odd gives even, so W remains ordinary). Thus one common local WΛbarφ correction solves mixed b and its permuted slots. Mirror W− with active barq chooses W−barΛφ, disjoint. Previous one-Λ± + two scalar bottom corrections unaffected (no W). A changed scalar moment can affect new broader one-active ordinary R/W/Λ combinations or higher-current equations, not asserted removed. Exact Schedule Null scalar conjugation preserves underlying identities; after plateau vanishing one-active Euler yields local numeric u degree≤1 in this selected W± roster. Need peer full tensor count and actual grading. No stress triple numerical claim or all-three-odd.

U13 narrow ACCEPT local tensor/graded W roster argument. Cross-arity precision: Λ+ is literal trace of barJ, so new WΛbarφ scalar correction entails corresponding W barJ barφ scalar triple correction, a previously solved lower one-active current divergence moment. Need choose its lift transverse in barJ slot to preserve that earlier pure-number-free scheme; local spin1 wedge degree2 may admit such a lift (next finite image test), but not yet assumed. Thus peer-accepted W b vanishing identical species and mixed local scalar solution as restricted scheme, not simultaneous all earlier current numeric rows.
## Exact transverse lift of mixed WΛbarφ degree2 correction (pays prior current trace issue here)
Let p momentum of ordinary Λ/barJ slot, q other independent ordinary W momentum. Desired spin1 trace T_(β;abc)=sym_abc ε_(βa) p_(b dotd) epsdot^{dotd dote} q_(c dote), the unique local selfdual wedge (weight degree2). Define symmetric abc local current tensor
K_(μ dotd;abc)=Σ_ν p_ν sym_abc [(S^+_(μν) ε)_(ab) q_(c dotd)],
S^+=[γμ,γν]_+/4, literal old t matrices. pμ K=0 identically by antisym μν, no inverse p. Its literal trace Σ_(μ,d,h) t^μ_(βd) epsdot^{dh} K_(μ h;abc) equals −T in old ε convention. Exact finite replay at p=e4,q=e1 yields all components ratio −1, no bad component; proper covariance plus unique degree2 selfdual wedge invariant extends to all p,q (or check raw polynomial). Thus multiply by fixed −1 and actual nonzero gamma-trace coefficient barr (literal factor from antisym trace convention) to lift ANY mixed WΛφ scalar correction into local WbarJφ polynomial preserving barJ divergence. This pays the previous cross-arity literal trace issue for the W mixed leaf, with no second distinguished current here. Actual lower current numeric divergence remains unchanged. Mirror analogous via exact conjugation. Need independent peer on finite lift and normalization; script:
```python
import sympy as s,itertools as it
I=s.I;e=s.Matrix([[0,1],[-1,0]]);ed=-e;Z=s.zeros(2);Id=s.eye(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
gm=[Z.row_join(-I*x).col_join((I*x).row_join(Z)) for x in sig]+[Z.row_join(Id).col_join(Id.row_join(Z))]
S={(m,n):((gm[m]*gm[n]-gm[n]*gm[m])/4)[:2,:2]*e for m,n in it.product(range(4),repeat=2)}
t=[I*x*e for x in sig]+[-e]
p=[0,0,0,1];q=t[0]
def K(m,d,abc):
 return s.simplify(sum(p[n]*sum(S[m,n][a,b]*q[c,d] for a,b,c in it.permutations(abc))/6 for n in range(4)))
def tr(b,abc):
 return s.simplify(sum(t[m][b,d]*ed.inv()[d,h]*K(m,h,abc) for m,d,h in it.product(range(4),range(2),range(2))))
P=t[3];Q=q
def target(b,abc):
 return s.simplify(sum(e[b,a]*sum(P[c,d]*ed.inv()[d,h]*Q[f,h] for d,h in it.product(range(2),repeat=2)) for a,c,f in it.permutations(abc))/6)
vals=[]
for b,*abc in it.product(range(2),repeat=4):
 v=tr(b,abc);w=target(b,abc)
 if w: vals.append(s.simplify(v/w))
 else: assert v==0
assert set(vals)=={-1}
print('PASS transverse trace lift')
```


Independent U13 narrow acceptance of actual symmetric chiral correction and double-transverse current lifts, and W± plus two scalar bottoms mixed transverse lift (preserves earlier current divergences). Antisymmetric stress trace local-image restrictions remain; no all higher arity/global E15 or score.
