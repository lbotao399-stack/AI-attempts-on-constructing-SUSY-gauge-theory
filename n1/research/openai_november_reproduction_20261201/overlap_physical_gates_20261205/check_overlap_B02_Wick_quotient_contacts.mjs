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

const A0=zero().map(zero);
for(let i=0;i<N;i+=2){A0[i][i+1]=1n;A0[i+1][i]=-1n;}
const etaFor=v=>A0.map(row=>row.reduce((s,c,i)=>s+c*v[i],0n));
const dot=(a,b)=>a.reduce((s,c,i)=>s+c*b[i],0n);
function plus(P,Q,k=1n){const R=new Map(P);for(const [m,c] of Q)addTo(R,m,k*c);return R;}
function wick(rows){if(!rows.length)return mon(0);
 const [v,...rest]=rows,Q=wick(rest);
 return plus(mul(lin(v),Q),der(Q,etaFor(v)));
}
function expand(rows) {if(!rows.length)return [[1n,[]]];
 const [v,...rest]=rows, ans=[];
 for(const [c,ws] of expand(rest)){
  ans.push([c,[v,...ws]]);
  for(let j=0;j<ws.length;j++){
   const a=c*dot(etaFor(v),ws[j])*(j%2?-1n:1n);
   if(a)ans.push([-a,ws.filter((_,i)=>i!==j)]);
  }
 }
 return ans;
}
const same=(P,Q)=>P.size===Q.size&&[...P].every(([m,x])=>Q.get(m)===x);
let checks=0,singular=0,activeContacts=0;
const chk=(c,m)=>{if(!c)throw Error(m);checks++;};
for(let trial=0;trial<600;trial++){
 const A=skew(trial%3===0), ex=expSkew(A), ex0=expSkew(A0), coord=trial%N;
 if(!pf(A))singular++;
 const eta=zero();eta[coord]=trial%2?1n:-1n;
 const v=Tmul(A0,eta), av=Tmul(A,eta), delta=v.map((c,i)=>c-av[i]);
 const k=trial%5, w=Array.from({length:k},()=>zero().map(rnd));
 const h=1+((trial+1)%3), minus=Array.from({length:h},()=>zero().map(rnd));
 for(const row of minus)row[coord]=0n;
 const Q=wick(w), P=wick([v,...w]), Nside=product(minus);
 const rhs=mul(mul(lin(delta),Q),Nside);
 chk(raw(ex,mul(P,Nside))===raw(ex,rhs),'inverse-free Wick null');
 chk(raw(ex0,mul(P,Nside))===0n,'free reflected-null');
 let deriv=Z();
 for(let j=0;j<w.length;j++)deriv=plus(deriv,wick(w.filter((_,i)=>i!==j)),dot(eta,w[j])*(j%2?-1n:1n));
 if(deriv.size)activeContacts++;
 chk(same(der(Q,eta),deriv),'derivative commutes with Wick transform');
 const rows=[v,...w], arr=expand(rows);
 let plain=Z();for(const [co,ws] of arr)plain=plus(plain,wick(ws),co);
 chk(same(plain,product(rows)),'inverse ordinary-to-Wick expansion');
}
return {checks,singular,activeContacts};
