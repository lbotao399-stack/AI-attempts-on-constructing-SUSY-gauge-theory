// Call with main runner output JSON passed as `input`.

const Z=10n**55n, z=[0n,0n],O=[Z,Z];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[1],a[1]-b[0]];
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),cl=(a,b)=>-fl(-a,b);
function mul(a,b){const q=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(q.reduce((a,b)=>a<b?a:b),Z),cl(q.reduce((a,b)=>a>b?a:b),Z)]}
function div(a,b){if(b[0]<=0n)throw Error("nonpositive pivot divisor "+b);return mul(a,[fl(Z*Z,b[1]),cl(Z*Z,b[0])])}
const A=input.rawFixed.map(r=>r.map(u=>u.map(v=>v.map(BigInt))));
const D=A.flat().map(u=>u[0]).reduce(add),L=21902400n*75n,sf=4n*75n*4225n*4225n;
const rf=[fl(Z*L,sf*sf),cl(Z*L,sf*sf)];
const G=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>mul(div(A[i%2][j%2][1+3*Math.floor(i/2)+Math.floor(j/2)],D),rf)));
function dec(x,d=31){const k=10n**BigInt(55-d);function f(t){const sign=t<0n?"-":"";t=t<0n?-t:t;const u=t.toString().padStart(d+1,"0");return sign+u.slice(0,-d)+"."+u.slice(-d)}return [f(fl(x[0],k)),f(cl(x[1],k))];}
const dot=(a,b)=>a.reduce((s,v,i)=>add(s,mul(v,b[i])),z);
function ldl(A){
 const L=A.map(r=>r.map(()=>z)),d=[];
 for(let i=0;i<A.length;i++){
  L[i][i]=O;let p=A[i][i];for(let k=0;k<i;k++)p=sub(p,mul(mul(L[i][k],L[i][k]),d[k]));
  if(p[0]<=0n)throw Error("not certified SPD");
  d.push(p);
  for(let j=i+1;j<A.length;j++){let a=A[j][i];for(let k=0;k<i;k++)a=sub(a,mul(mul(L[j][k],L[i][k]),d[k]));L[j][i]=div(a,p);}
 }
 return [L,d];
}
function diagSolve(L,w){const y=[];for(let i=0;i<w.length;i++){let p=w[i];for(let k=0;k<i;k++)p=sub(p,mul(L[i][k],y[k]));y.push(p)}return y;}
const vv=[O,O], target=dot(vv,[dot(G[0].slice(0,2),vv),dot(G[1].slice(0,2),vv)]);
function analyze(ix){
 const N=ix.map(i=>ix.map(j=>G[i][j])),[L,d]=ldl(N), y=diagSolve(L,ix.map(i=>dot(G[i].slice(0,2),vv)));
 const q=y.reduce((a,v,i)=>add(a,div(mul(v,v),d[i])),z);
 const Y=[0,1].map(j=>diagSolve(L,ix.map(i=>G[i][j]))),P=[0,1].map(i=>[0,1].map(j=>Y[i].reduce((a,v,k)=>add(a,div(mul(v,Y[j][k]),d[k])),z)));
 const res=P.map((r,i)=>r.map((v,j)=>sub(G[i][j],v)));
 const det=sub(mul(res[0][0],res[1][1]),mul(res[0][1],res[1][0]));
 return {pivots:d.map(x=>dec(x)),lower:dec(q),fraction:dec(div(q,target)),resDet:dec(det)};
}
function single(i){
 const w=add(add(G[i][i],G[i+1][i]),add(G[i][i+1],G[i+1][i+1])),
  b=add(add(G[i][0],G[i+1][0]),add(G[i][1],G[i+1][1])),
  q=div(mul(b,b),w);
 return {w:dec(w),b:dec(b),lower:dec(q),fraction:dec(div(q,target))};
}
console.log({target:dec(target),fixed:analyze([2,3]),transport:analyze([4,5]),joint:analyze([2,3,4,5]),singleFixed:single(2),singleTransport:single(4)});
