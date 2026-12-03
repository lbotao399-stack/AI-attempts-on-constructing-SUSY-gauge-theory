"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)};
const A=[[-1,2,2,0],[2,-1,2,0],[2,2,-1,0],[0,0,0,3]], I=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>+(i===j)));
const tr=a=>a[0].map((_,i)=>a.map(r=>r[i])),mm=(a,b)=>a.map(r=>b[0].map((_,i)=>r.reduce((s,v,j)=>s+v*b[j][i],0))),mv=(a,x)=>a.map(r=>r.reduce((s,v,j)=>s+v*x[j],0)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.slice(0,i).concat(a.slice(i+1))).map(p=>[x,...p])):[[]],perms=perm([0,1,2,3]),par=p=>{let n=0;for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++)n+=+(p[i]>p[j]);return n%2?-1:1};
const group=[];for(let p of perms)for(let mask=0;mask<16;mask++){let s=p.map((_,i)=>mask>>i&1?-1:1),g=I.map((r,i)=>r.map((_,j)=>j===p[i]?s[i]:0)),B=mm(mm(A,g),A);
 let common=B.flat().every(v=>v%9===0)&&B.every(r=>r.filter(v=>Math.abs(v)===9).length===1&&r.filter(v=>v!==0).length===1);
 let expected=p[3]===3&&s[0]===s[1]&&s[1]===s[2];ck(common===expected,"common group");if(common)group.push({p,s,det:par(p)*s.reduce((a,b)=>a*b,1)})
}
ck(group.length===24&&group.filter(g=>g.det===1).length===12&&eq(mm(A,A),I.map(r=>r.map(x=>9*x))),"orthogonal involution");
const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){let c=a%b;a=b;b=c}return a};const choose=(a,k)=>k===0?[[]]:a.flatMap((x,i)=>choose(a.slice(i+1),k-1).map(r=>[x,...r]));
function det(M){let p=perm(M.map((_,i)=>i));return p.reduce((s,v)=>s+par(v)*v.reduce((t,j,i)=>t*M[i][j],1),0)}
let smith=[];for(let k=1;k<=4;k++){let d=0;for(let r of choose([0,1,2,3],k))for(let c of choose([0,1,2,3],k))d=gcd(d,det(r.map(i=>c.map(j=>A[i][j]))));smith.push(d)}ck(eq(smith,[1,3,9,81]),"Smith determinants");
function orbitDim(G,d,rep){let seen=new Set(),dim=0;for(let i=0;i<d;i++)for(let j=i;j<d;j++){let key=i+","+j;if(seen.has(key))continue;let signs=new Map([[key,1]]),stack=[[i,j,1]],bad=false;while(stack.length){let [u,v,w]=stack.pop();for(let g of G){let [p,s]=rep(g),a=p[u],b=p[v],k=[Math.min(a,b),Math.max(a,b)].join(","),t=w*s[u]*s[v];if(signs.has(k)){if(signs.get(k)!==t)bad=true}else{signs.set(k,t);stack.push([a,b,t])}}}for(let k of signs.keys())seen.add(k);if(!bad)dim++}return dim}
const curv=g=>{let p=g.p.slice(0,3),s=g.s[0],t=g.s[3];return[p.concat(p.map(i=>i+3)),[s*t,s*t,s*t,par(p),par(p),par(p)]]};
ck(orbitDim(group,6,curv)===4&&orbitDim(group.filter(g=>g.det===1),6,curv)===6&&orbitDim(group,4,g=>[g.p,g.s])===3,"tensor channels");
let lattice=0;for(let a=-5;a<=5;a++)for(let b=-5;b<=5;b++)for(let c=-5;c<=5;c++)for(let t=-2;t<=2;t++){
 let x=[a,b,c,t],y=mv(A,x),good=y.every(v=>v%3===0);ck(good===((a+b+c)%3===0),"coincidence");if(good){let z=y.map(v=>v/3);ck(z.every((v,i)=>(v-x[i])%2===0)&&eq(mv(A,z),x.map(v=>3*v)),"seam invariant")}lattice++;
}
const cell=[];for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let t=-2;t<=2;t++){let x=[a,b,c,t];if(mv(A,x).every(v=>Math.abs(v)<=4))cell.push(x)}
ck(cell.length===81,"cell count");
const key=x=>x.join(","),C=new Set(cell.map(key)),plus=(x,e)=>x.map((v,j)=>j===e[0]?v+e[1]:v),word=x=>x.flatMap((v,j)=>Array.from({length:Math.abs(v)},()=>[j,Math.sign(v)]));
const words=x=>{let w=word(x),set=new Map(perm(w.map((_,j)=>j)).map(p=>{let r=p.map(i=>w[i]);return[JSON.stringify(r),r]}));return [...set.values()]};
let reps=0,paths=0,coarse=0,swap=0,mom=0;
for(let i=0;i<cell.length;i++){for(let j=i+1;j<cell.length;j++){let d=cell[i].map((v,k)=>v-cell[j][k]);ck(!mv(A,d).every(v=>v%9===0),"distinct quotient reps");reps++}
 for(let w of words(cell[i])){let x=[0,0,0,0];ck(w.length<=4,"path length");for(let e of w){x=plus(x,e);ck(C.has(key(x)),"path stays cell")}ck(eq(x,cell[i]),"root endpoint");paths++}
}
const MOM=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>cell.reduce((s,x)=>{let z=mv(A,x);return s+z[i]*z[j]},0)));
ck(eq(MOM,[[540,54,54,0],[54,540,54,0],[54,54,540,0],[0,0,0,486]]),"cell moment");mom=16;
for(let i=0;i<4;i++){let x=tr(A)[i],W=words(x);ck(W.length===(i===3?1:30),"coarse path roster");for(let w of W){let y=w.reduce(plus,[0,0,0,0]);ck(eq(y,x),"coarse endpoint");coarse++}
 for(let w of W)for(let v of W){let labels=v.map(e=>e.join(",")),used=new Set(),seq=w.map(e=>{let j=labels.findIndex((q,k)=>q===e.join(",")&&!used.has(k));used.add(j);return j});let n=0;for(let j=0;j<seq.length;j++)for(let k=j+1;k<seq.length;k++)n+=+(seq[j]>seq[k]);ck(n<=8,"8 swap bound");swap++}
}
const mod=x=>(x%109+109)%109,pow=(x,n)=>{let s=1;while(n--)s=mod(s*x);return s};let r=2;while(!(pow(r,9)===1&&pow(r,3)!==1))r++;let aliases=new Map();for(let a=0;a<9;a++)for(let b=0;b<9;b++)for(let c=0;c<9;c++)for(let d=0;d<9;d++){let x=mv(A,[a,b,c,d]).map(v=>(v%9+9)%9);aliases.set(key(x),x)}
ck(aliases.size===81,"alias count");for(let k of aliases.values()){let s=cell.reduce((v,x)=>mod(v+pow(r,(k.reduce((w,z,i)=>w+z*x[i],0)%9+9)%9)),0);ck(s===(k.every(v=>v===0)?81:0),"character alias cancellation")}
console.log(`PASS B4=384 Smith=4 lattice=${lattice} tensor=3 quotient=${reps} paths=${paths} coarse=${coarse} swap=${swap} moments=${mom} aliases=${aliases.size}`);
const gcdB=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a},rat=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcdB(a,b);return[a/g,b/g]},ra=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),rn=a=>[-a[0],a[1]],rs=(a,b)=>ra(a,rn(b)),rm=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),rd=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),rle=(a,b)=>a[0]*b[1]<=b[0]*a[1],re=(a,b)=>a[0]===b[0]&&a[1]===b[1],rpow=(a,n)=>{let s=rat(1);while(n--)s=rm(s,a);return s};
let seed=17n;const rng=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n))},diag=[[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]];
const edges=[];for(let x of cell)for(let j=0;j<4;j++){let y=plus(x,[j,1]);if(C.has(key(y)))edges.push([x,[j,1],y])}
let pins=0,gauss=0;
for(let z=0;z<110;z++){
 let links=new Map(edges.map(([x,e])=>[key(x)+":"+e[0],diag[rng(4)]])),f=new Map(cell.map(x=>[key(x),Array.from({length:3},()=>BigInt(rng(13)-6))])),root=f.get("0,0,0,0");
 let E=rat(0),Q=[rat(0),rat(0),rat(0)],S=[rat(0),rat(0),rat(0)],l2=0n,grad=0n;
 for(let [x,e,y]of edges){let U=links.get(key(x)+":"+e[0]),a=f.get(key(x)),b=f.get(key(y));for(let j=0;j<3;j++)grad+=(a[j]-BigInt(U[j])*b[j])**2n}
 for(let x of cell){let F=f.get(key(x)),W=words(x),avg=[rat(0),rat(0),rat(0)],wx=rat(1,W.length);for(let w of W){let h=[0,0,0,0],T=[1,1,1];for(let e of w){let v=plus(h,e),u=links.get(key(e[1]===1?h:v)+":"+e[0]);T=T.map((x,j)=>x*u[j]);h=v}
  for(let j=0;j<3;j++){avg[j]=ra(avg[j],rm(wx,rat(T[j])));E=ra(E,rm(wx,rat((BigInt(T[j])*F[j]-root[j])**2n)))}
 }
 for(let j=0;j<3;j++){Q[j]=ra(Q[j],rm(rat(F[j],9),avg[j]));S[j]=ra(S[j],rm(rat(1,81),rm(avg[j],avg[j])));l2+=F[j]*F[j]}
 }
 let q2=Q.reduce((s,v)=>ra(s,rm(v,v)),rat(0));ck(S.every(v=>rle(rat(1,81),v)&&rle(v,rat(1))),"block QQ^T floor");
 ck(rle(E,rat(324n*grad))&&rle(rat(l2),ra(rm(rat(6),E),rm(rat(4),q2))),"path pin energy");
 pins++;
}
// exterior algebra: ψ bits 0,1; η bits2,3; J bits4,5, fixed ascending orientation.
const ga=(a,b)=>{let c=new Map(a);for(let [k,v]of b)c.set(k,ra(c.get(k)||rat(0),v));return c},gs=(a,s)=>new Map([...a].map(([k,v])=>[k,rm(v,s)])),gm=(a,b)=>{let c=new Map();for(let [i,x]of a)for(let [j,y]of b){if(i&j)continue;let p=0;for(let k=0;k<6;k++)if(i>>k&1)for(let l=0;l<k;l++)p^=j>>l&1;let u=i|j,v=rm(x,y);c.set(u,ra(c.get(u)||rat(0),p?rn(v):v))}return c};
const varg=i=>new Map([[1<<i,rat(1)]]),one=new Map([[0,rat(1)]]),ex=a=>{let p=one,s=one;for(let n=1;n<=6;n++){p=gs(gm(p,a),rat(1,n));s=ga(s,p)}return s},intPsi=a=>new Map([...a].filter(([k])=>(k&3)===3).map(([k,v])=>[k^3,v])),same=(a,b)=>[...new Set([...a.keys(),...b.keys()])].every(k=>re(a.get(k)||rat(0),b.get(k)||rat(0)));
const [p0,p1,e0,e1,j0,j1]=[0,1,2,3,4,5].map(varg);
for(let d=1n;d<=8n;d++)for(let a=1n;a<=8n;a++){
 const k=d+a,tmp=ga(gs(gm(p0,p1),rat(-d)),ga(gs(gm(ga(e0,gs(p0,rat(-1))),ga(e1,gs(p1,rat(-1)))),rat(-a)),ga(gm(j0,p0),gm(j1,p1))));
 const lhs=gs(intPsi(ex(tmp)),rat(-1,a)),out=rs(rat(a),rat(a*a,k));
 const rhs=gs(ex(ga(gs(gm(e0,e1),rn(out)),ga(gs(ga(gm(j0,e0),gm(j1,e1)),rat(a,k)),gs(gm(j0,j1),rat(1,k))))),rat(k,a));
 ck(same(lhs,rhs),"Grassmann signed Schur contacts");gauss++;
}
console.log(`PASS pins=${pins} signedSchur=${gauss}`);
