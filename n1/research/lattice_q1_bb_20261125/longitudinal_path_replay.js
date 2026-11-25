'use strict';
// Exact finite-site test. The quaternion basis is 1,e1,e2,e3 with ei=2 Ti.
// P[n] and T[n] are nth g derivatives at zero; T=(2/g)QP.
// Sample the coefficient linear in the odd Q source using commuting inputs.
// Common overall curvature, trace and factorial normalizations do not affect
// the tests. The two chiral spin relations are imposed at every site.
const z=()=>Array(8).fill(0n), unit=()=>[1n,...Array(7).fill(0n)];
const add=(a,b)=>a.map((x,j)=>x+b[j]), sc=(a,k)=>a.map(x=>x*BigInt(k));
const I=a=>a.map((x,j)=>j<4?-a[j+4]:a[j-4]);
const mul=(a,b)=>{
  const c=z();
  for(let r=0;r<8;r++) for(let s=0;s<8;s++) if(a[r] && b[s]){
    const x=r%4,y=s%4;
    let sign=(r>=4&&s>=4)?-1n:1n;
    if(x&&y){ if(x===y) sign=-sign; else if(y!==x%3+1) sign=-sign; }
    c[(r<4)===(s<4)?(x^y):4+(x^y)] += sign*a[r]*b[s];
  }
  return c;
};
const bracket=(a,b)=>add(mul(a,b),sc(mul(b,a),-1));
const C=[[1,0,0,0],[1,1,0,0],[1,2,1,0],[1,3,3,1]];
const series=(n,f)=>Array.from({length:n+1},(_,j)=>f(j));
const sm=(a,b,n)=>series(n,k=>{
  let q=z(); for(let j=0;j<=k;j++) q=add(q,sc(mul(a[j],b[k-j]),C[k][j])); return q;
});
const sadd=(a,b)=>a.map((x,j)=>add(x,b[j]));
const zero3=()=>series(2,z);
const dims=[4,4,4,6];
const step=(x,d)=>x.map((v,j)=>j===Math.abs(d)-1?(v+Math.sign(d)+dims[j])%dims[j]:v);
const rev=p=>p.slice().reverse().map(d=>-d);
const seed=(x,i,j)=>x.reduce((h,v,k)=>(h*37+v*(19+j+13*k))%1009,19*i+41*j+311);
const adj=(x,i)=>[0n,...[1,2,3].map(j=>BigInt(seed(x,i,j)%7-3)),0n,0n,0n,0n];
const m=(x,d)=>d%2===0?I(adj(x,20+d-1)):adj(x,20+d);
const scalar=(x,seedId)=>BigInt(seed(x,seedId,8)%11-5);
const grad=(x,d,c,j)=>{const a=z(); a[c]=scalar(x,j)-scalar(step(x,d),j);return a;};
const assert=(ok,where)=>{if(!ok)throw new Error(where);};
function make(c,j,u,v,c2=c,commShift=0) {
  const links=new Map(), paths=new Map(), bs=new Map();
  function Aat(x,mu){
    const a=add(adj(x,mu),add(sc(grad(x,mu,c,j),u),sc(grad(x,mu,c2,j+19),v)));
    if(!commShift)return a;
    const w=z(); w[c]=scalar(x,j)+scalar(step(x,mu),j);
    return add(a,sc(bracket(w,grad(x,mu,c2,j+19)),commShift));
  }
  function edge(x,d) {
    const y=step(x,d), mu=Math.abs(d), s=d>0?1:-1, base=d>0?x:y;
    const key=[...x,d].join(',');
    if(links.has(key))return links.get(key);
    const A=sc(Aat(base,mu),s);
    const L=series(3,k=>k===0?unit():z());
    for(let k=1;k<=3;k++)L[k]=mul(L[k-1],A);
    const S=L.map(q=>sc(add(mul(m(x,mu),q),mul(q,m(y,mu))),s));
    const r=[L,S]; links.set(key,r); return r;
  }
  function path(x,p) {
    const key=x.join(',')+':'+p.join(',');
    if(paths.has(key))return paths.get(key);
    let P=series(3,k=>k===0?unit():z()),T=series(3,z);
    for(const d of p) {
      const [L,S]=edge(x,d);
      T=sadd(sm(T,L,3),sm(P,S,3)); P=sm(P,L,3); x=step(x,d);
    }
    const q=[P,T];paths.set(key,q);return q;
  }
  function F(x,mu,nu,improved){
    const key=[...x,mu,nu,Number(improved)].join(',');
    if(bs.has(key))return bs.get(key);
    let b=zero3(), qb=zero3(), d2=z();
    const roots=[[mu,nu,-mu,-nu],[nu,-mu,-nu,mu],[-mu,-nu,mu,nu],[-nu,mu,nu,-mu]];
    const comp=[1,2,3,4].filter(d=>d!==mu&&d!==nu);
    const strides=d=>[[[],2],[[d],1],[[-d],1]];
    const supports=improved?[comp,rev(comp).map(d=>-d)].flatMap(([a,b])=>
      strides(a).flatMap(([p,u])=>strides(b).map(([q,v])=>[[...p,...q],u*v]))):[[[],1]];
    function dc(start,p){
      let n=z(); for(const d of p){
        const y=step(start,d), mu=Math.abs(d), A=Aat(d>0?start:y,mu);
        n=add(n,sc(bracket(A,bracket(A,add(m(start,mu),m(y,mu)))),Math.sign(d))); start=y;
      }return n;
    }
    for(const [p,w] of supports) for(const root of roots){
      const [L,T]=path(x,[...p,...root,...rev(p)]);
      const [R,U]=path(x,[...p,...rev(root),...rev(p)]);
      b=sadd(b,series(2,k=>sc(add(L[k+1],sc(R[k+1],-1)),w*(6/(k+1)))));
      if(improved)d2=add(d2,sc(dc(p.reduce(step,x),root),2*w));
      qb=sadd(qb,series(2,k=>sc(add(T[k],sc(U[k],-1)),w*6)));
    }
    bs.set(key,[b,qb,d2]);return [b,qb,d2];
  }
  function b(x){
    let a=zero3(), d=zero3(), r=z();
    for(const [mu,nu,phase] of [[1,3,1],[1,4,2],[2,3,2],[2,4,-1]]){
      const [f,q,t]=F(x,mu,nu,true);
      const spin=r=>r.map(t=>phase===2?I(t):sc(t,phase));
      a=sadd(a,spin(f)); d=sadd(d,spin(q)); r=add(r,spin([t])[0]);
    }
    return [a,d,r];
  }
  const take=(p,n)=>p.slice(0,n+1);
  const term=(fs,n)=>fs.slice(1).reduce((a,b)=>sm(a,b,n),take(fs[0],n));
  const tr=a=>[a[0],a[4]];
  const cmul=([a,b],[c,d])=>[a*c-b*d,b*c+a*d];
  const x=[0,0,0,0], a=[2,1,0,4], t=[1,1,1,4], pt=[-1,3];
  const f=F(a,1,3,false)[0];
  const [J]=path(a,pt), [Ji]=path(t,rev(pt));
  const W=[adj(t,99),z(),z()];
  const Y=term([f,J,W,Ji],1).map(tr);
  const out=[];
  for(const p of [[2],[-2],[1,3],[3,1]]){
    const y=p.reduce(step,x), [bx,qx,jx]=b(x), [by,qy,jy]=b(y);
    const [P,T]=path(x,p), [R,U]=path(y,rev(p));
    const timesg=t=>[z(),t[0],sc(t[1],2)];
    const D0=term([qx,P,by,R],2);
    const D1=term([bx,P,qy,R],2);
    const D2=term([bx,timesg(T),by,R],2);
    const D3=term([bx,P,by,timesg(U)],2);
    const E=sadd(sadd(D0,D1),sadd(D2,D3)).map(tr);
    const per=(parts)=>parts.reduce(([a,b],p)=>[a+p[0],b+p[1]],[0n,0n]);
    const EY=[cmul(E[0],Y[0]),cmul(E[1],Y[0]),
      per([cmul(E[2],Y[0]),cmul(E[1],Y[1]).map(x=>2n*x)])];
    const isolate=tr(add(mul(jx,by[0]),mul(bx[0],jy)));
    out.push({E,Y,EY,isolate});
  }
  return out;
}
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
const diff=(a,b,c,d)=>a.map((x,i)=>x-b[i]-c[i]+d[i]);
let nontrivial=0, isolated=0;
for(const c of [1,2,3]){
  const r=[[0,0],[1,0],[0,1],[1,1]].map(([u,v])=>make(c,3,u,v));
  for(let p=0;p<4;p++){
    const s=r.map(a=>a[p]);
    for(const a of s)assert(eq(a.E[0],[0n,0n]),'chiral free null');
    for(const a of s.slice(1)){
      assert(eq(a.E[1],s[0].E[1]),'first endpoint gradient');
      assert(eq(a.Y[0],s[0].Y[0]),'first spectator gradient');
    }
    for(const k of ['E','EY'])assert(eq(diff(...[3,1,2,0].map(i=>s[i][k][2])),[0n,0n]),'same-color mixed gradient: '+k);
    
    const d2=diff(...[3,1,2,0].map(i=>s[i].isolate));
    const rest=diff(...[3,1,2,0].map(i=>s[i].E[2].map((v,j)=>v-s[i].isolate[j])));
    assert(eq(d2,rest.map(v=>-v)),'isolate+remainder');
    if(!eq(d2,[0n,0n]))isolated++;
  }
}
const other=[[1,1],[1,-1],[-1,1],[-1,-1]].map(([u,v])=>make(1,3,u,v,2));
const [plus,minus]=[1,-1].map(t=>make(1,3,0,0,2,t));
for(let p=0;p<4;p++){
  // Mixed central stencil equals 4*d_eta*d_omega E[2].
  // commShift adds 2*[(omega_s+omega_t)/2,eta_s-eta_t].
  const l=diff(...other.map(a=>a[p].E[2]));
  const r=plus[p].E[1].map((v,j)=>-2n*(v-minus[p].E[1][j]));
  assert(eq(l,r),'cross-color Hessian commutator identity');
  if(!eq(l,[0n,0n]))nontrivial++;
}
assert(isolated>0,'isolated D2 must see at least one same-color Hessian');
assert(nontrivial>0,'cross-color control must produce a nonzero Hessian');
console.log('12 exact endpoint+spectator mixed gradient checks; '+nontrivial+' nonzero cross-color commutator identities; '+isolated+' nonzero isolated D2 Hessians canceled by the other endpoint terms');
