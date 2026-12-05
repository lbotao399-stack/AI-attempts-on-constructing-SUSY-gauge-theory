// Exact Majorana Berezin replacement and shifted-Pf source coefficient, incl singular candidates.
const N=8, ALL=(1<<N)-1;
const Z=()=>new Map();
const mon=(m,c=1n)=> c?new Map([[m,c]]):Z();
function addTo(P,m,c){let v=(P.get(m)??0n)+c;if(v)P.set(m,v);else P.delete(m);}
function mul(P,Q){const R=Z();for(const [a,c] of P)for(const [b,d] of Q){if(a&b)continue;let n=0;for(let i=0;i<N;i++)if(a>>i&1)for(let j=0;j<i;j++)if(b>>j&1)n++;addTo(R,a|b,n&1?-c*d:c*d);}return R;}
function lin(a){const P=Z();for(let i=0;i<N;i++)if(a[i])P.set(1<<i,a[i]);return P;}
function der(P,eta){const R=Z();for(const [m,c] of P){let parity=0;for(let i=0;i<N;i++)if(m>>i&1){addTo(R,m^(1<<i),c*eta[i]*(parity?-1n:1n));parity^=1;}}return R;}
const product=rows=>rows.reduce((q,w)=>mul(q,lin(w)),mon(0));
function expSkew(A){let P=mon(0);for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)if(A[i][j]){let T=mon(0);T.set((1<<i)|(1<<j),A[i][j]);P=mul(P,T);}return P;}
const pf=A=>expSkew(A).get(ALL)??0n;
const raw=(Exp,P)=>mul(P,Exp).get(ALL)??0n;
const zero=()=>[...Array(N)].map(()=>0n);
const Tmul=(A,v)=>zero().map((_,j)=>A.reduce((s,row,i)=>s+row[j]*v[i],0n));
function shift(A,rows,z){return A.map((row,i)=>row.map((a,j)=>a+rows.reduce((s,u,k)=>{if(k%2)return s;let v=rows[k+1];return s+z[k/2]*(u[i]*v[j]-v[i]*u[j]);},0n)));}
let st=23449911;const rnd=()=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return BigInt(st%11)-5n;};
function skew(isSingular){const A=zero().map(zero);for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){if(!isSingular||j<N-2){A[i][j]=rnd();A[j][i]=-A[i][j];}}return A;}
const A0=zero().map(zero);for(let i=0;i<N;i+=2){A0[i][i+1]=BigInt(i+1);A0[i+1][i]=-A0[i][i+1];}
let checks=0,singular=0,nontrivial=0;
const check=(x,msg)=>{if(!x)throw Error(msg);checks++;};
for(let tr=0;tr<720;tr++){
 const A=skew(tr%3===0), exp=expSkew(A);
 if(pf(A)===0n)singular++;
 const eta=zero(), k=tr%N;eta[k]=tr%2?1n:-2n;
 const v=Tmul(A0,eta), av=Tmul(A,eta), delta=v.map((c,i)=>c-av[i]);
 const d=1+2*(tr%4), rows=Array.from({length:d},()=>zero().map(rnd));
 const noContacts=tr%2===0;
 if(noContacts)for(const w of rows)w[k]=0n;
 const Q=product(rows), dQ=der(Q,eta);
 const lhs=raw(exp,mul(lin(v),Q)), rhs=raw(exp,mul(lin(delta),Q))-raw(exp,dQ);
 check(lhs===rhs,'Berezin contact sign/replacement');
 if(noContacts){check(dQ.size===0,'null contact');check(lhs===raw(exp,mul(lin(delta),Q)),'inverse-free null');}
 if(raw(exp,dQ)!==0n)nontrivial++;
 let coefficient=0n;const entire=[v,...rows], h=entire.length/2;
 for(let b=0;b<(1<<h);b++){
  let w=1n;const z=Array.from({length:h},(_,j)=>{if(b>>j&1)return 1n;w=-w;return 0n;});
  coefficient+=w*pf(shift(A,entire,z));
 }
 check(coefficient===lhs,'finite-rank Pf cofactor orientation');
}
return {checks,singular,nontrivialContacts:nontrivial};
