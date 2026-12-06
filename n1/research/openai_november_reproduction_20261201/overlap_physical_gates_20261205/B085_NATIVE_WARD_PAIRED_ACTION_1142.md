# B08.5 original two-distance paired-action criterion, 11:42 UTC

Independent Ward lane. Read upstream #408 exact two-distance Ward identity and weak-coupling residue proof, and the draft #268 fixed-distance absolute coupling margin.

At fixed physical box, cutoff and actual coupling β write W_i=∫u_{τ,i} e^{−βE}dν and S_i=∫u_{s,i} e^{−βE}dν for i=t,u. Keep the canonical AP seam, full ordered undivided marks, common collar–Haar dν, original centered sink stencils, and Z. The original normalized cross is Δ=(S_t W_u−S_u W_t)/Z². When W_t W_u>0 and both fits are regular, original mixing is M_i=−S_i/W_i. Let q_i be any two deterministic artifact targets; e.g. q_i=α/t_i² with α>0 as a test, or each exact finite-period ordered residue from #408. Do not insert α=3/2 as a theorem at t/N=1/4 or 1/3; the quoted outer limit needs N/t→∞.

For arbitrary absolutely continuous common action profile b on [0,L], set z_i=u_{s,i}+[b(E)+q_i]u_{τ,i}. Give the real signed action law ν_i(B)=W_i^{−1}∫_{E∈B}u_{τ,i}e^{−βE}dν total mass one; no pointwise division by τ, inverse or Pfaffian. F_i(e)=ν_i([0,e]). Define H=∫z_t e^{−βE}dν/W_t−∫z_u e^{−βE}dν/W_u. Then exactly
M_t−M_u=q_t−q_u−∫₀ᴸ b′(e)[F_t(e)−F_u(e)]de−H.
Proof: substitute z_i. The signed Stieltjes identity follows by Fubini from b(x)=b(L)−∫_x^L b′(e)de and total mass zero of ν_t−ν_u. Endpoints or atoms do not change the formula. The original Δ equals −(W_tW_u/Z²)(M_t−M_u). If q_t−q_u>0, any bound |H|+∫|b′||F_t−F_u|<q_t−q_u yields strict negative original Δ and lower margin (W_tW_u/Z²) times the positive difference. The integral term is exactly the sharp supremum over b with pointwise derivative budget, by choosing b′ adapted to the sign of the CDF difference. Constant common radiative mixing cancels whatever its magnitude. Action-dependent common mixing also cancels exactly when the two normalized signed action pushforwards coincide. This is a condition on actual marks, not a modeled Gibbs law.

For b(e)=b₀+b₁(e−e*)+r(e), ||r′||∞≤ε, use ∂βlog|W_i|=−∫e dν_i. Then ∫b d(ν_t−ν_u)=−b₁(∂βlog|W_t|−∂βlog|W_u|)+remainder with absolute size ≤ε∫|F_t−F_u|. The log-slope difference is identical for original normalized readings W_i/Z. This replaces the leading CDF bound by a directly computable single action insertion in each literal mark. Contrast H should be bounded jointly (or after the same law conditional subtraction), not by separate unsigned O(g²) perturbative corrections. To get a nonvanishing physical continuum margin one still needs native lower bounds on both W_i/Z and an o(t^{-2}) weighted contrast/remainder at the running coupling; these are not proved. No gate or score. No native physical integral computed.

BigInt fixture produced 48,041 exact checks, including 4,412 strict sign certificates. 12,192 tested cases had a locally negative τ weight. The weights and actions are discrete algebra tests, not physical overlap fixtures.

```js
let n=0,accepted=0;
function ck(x){if(!x)throw Error("bad at "+n);n++;}
const E=[0n,1n,3n,7n], b=E.map(e=>e*e+3n*e-8n),w=[8n,4n,2n,1n];
const sum=(as)=>as.reduce((a,b)=>a+b,0n),abs=x=>x<0n?-x:x; let absS=0;
for(let p=0;p<625;p++)for(let q=0;q<625;q+=7){
 const decode=d=>w.map((x,j)=>x*(BigInt(Math.floor(d/5**j)%5)-2n));
 const P=decode(p),Q=decode(q),t=sum(P),u=sum(Q);if(t<=0n||u<=0n)continue;
 const d=12n,c=2n, R=E.map((e,j)=>w[j]*(e+BigInt((p+j)%3)-3n)), W=E.map((e,j)=>w[j]*(2n*e-BigInt((q+j)%5)));
 const X=P.map((x,j)=>R[j]-(b[j]+d)*x),Y=Q.map((x,j)=>W[j]-(b[j]+c)*x);
 const D=P.map((x,j)=>x*u-Q[j]*t);
 const C=sum(E.slice(0,-1).map((_,j)=>(b[j+1]-b[j])*sum(D.slice(0,j+1))));
 const H=sum(R)*u-sum(W)*t,opp=sum(Y)*t-sum(X)*u;
 ck(sum(D)===0n);
 ck(sum(b.map((bj,j)=>bj*D[j]))===-C);
 ck(opp===(d-c)*t*u-C-H);
 if(abs(C)+abs(H)<(d-c)*t*u){accepted++;ck(opp>0n);ck(opp>=(d-c)*t*u-abs(C)-abs(H))}
 if(P.some(x=>x<0n)||Q.some(x=>x<0n))absS++;
}
const A=[1000n,10n,-7n,3n], B=A.map(x=>54321n*x);const M=A.map((a,i)=>-(100n*b[i]+12n)*a), N=B.map((a,i)=>-(100n*b[i]+2n)*a);
ck(sum(N)*sum(A)-sum(M)*sum(B)===10n*sum(A)*sum(B));
console.log({checks:n,accepted,withSignedWeights:absS});
```

