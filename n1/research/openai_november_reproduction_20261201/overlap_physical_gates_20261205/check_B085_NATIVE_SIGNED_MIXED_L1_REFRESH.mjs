// Exact product-refresh and literal signed mixed L1 replay (integer denominators).
const n=6,V=1<<n,B=(x,i)=>(x>>i)&1,ab=x=>x<0n?-x:x;
let checks=0;const ck=x=>{if(!x)throw Error("check "+checks);checks++};
for(let seed=0;seed<42;seed++){
 const A=[[0,3],[1,5],[2,4]];
 const p=Array.from({length:n},(_,i)=>[1n+BigInt((seed+i)%4),1n+BigInt((2*seed+i*i)%6)]),
 z=p.map(a=>a[0]+a[1]), t=p.map((_,i)=>BigInt((seed+i)%5)), d=5n, ds=z.map(s=>s*d),
 D=ds.reduce((a,b)=>a*b,1n), Dp=z.reduce((a,b)=>a*b,1n);
 const w=Array.from({length:V},(_,x)=>p.reduce((a,g,i)=>a*g[B(x,i)],1n));
 const f=Array.from({length:V},(_,x)=>BigInt((x*x+3*seed*x+7*(x>>2))%67-33));
 const plus=(u,v)=>u.map((x,i)=>x+v[i]), sc=(u,m)=>u.map(x=>x*m);
 const T=(u,i)=>u.map((x,j)=>(d-t[i])*z[i]*x+t[i]*(p[i][0]*u[j&~(1<<i)]+p[i][1]*u[j|(1<<i)]));
 const Q=(u,i)=>u.map((x,j)=>z[i]*x-p[i][0]*u[j&~(1<<i)]-p[i][1]*u[j|(1<<i)]);
 const mass=u=>u.reduce((s,v,i)=>s+w[i]*v,0n),l1=u=>u.reduce((s,v,i)=>s+w[i]*ab(v),0n);
 const dt=A.map(a=>a.reduce((x,i)=>x*ds[i],1n));
 const apply=(u,a)=>A[a].reduce(T,u);
 let g=f; for(let a=0;a<3;a++){ g=plus(sc(g,dt[a]),sc(apply(g,a),-1n)); ck(mass(g)===0n);}
 let g0=sc(f,D);
 for(let m=1;m<8;m++){
  let parity=0, den=D, u=f;
  for(let a=0;a<3;a++)if(B(m,a)){parity++;den/=dt[a];u=apply(u,a);}
  ck(mass(u)*den===D*mass(f));g0=plus(g0,sc(u,(parity%2?-1n:1n)*den));
 }
 g.forEach((x,i)=>ck(x===g0[i]));
 let u=0n;for(const i of A[0])for(const j of A[1])for(const k of A[2]){
  const I=[i,j,k], Qd=z[i]*z[j]*z[k];
  const r=l1(I.reduce(Q,f));
  u+=D/(d**3n*Qd)*t[i]*t[j]*t[k]*r;
  let aj=0n;
  for(let x=0;x<V;x++)for(let b=0;b<8;b++){
    let diff=0n,wt=w[x];
    for(let j0=0;j0<3;j0++)wt*=p[I[j0]][B(b,j0)];
    for(let c=0;c<8;c++){
      let y=x,sign=1n;
      for(let a=0;a<3;a++)if(B(c,a)){y=(y&~(1<<I[a]))|(B(b,a)<<I[a]);sign=-sign;}
      diff+=sign*f[y];
    }
    aj+=wt*ab(diff);
  }
  ck(r<=aj); // both are normalized by Dp Qd
 }
 ck(l1(g)<=u);ck(l1(g)<=l1(sc(f,D))*8n);
 // Bernoulli exponential moment evaluated at 3/4, including 0 and full refresh cases.
 let em=0n,ep=1n;for(let i=0;i<n;i++)ep*=4n*(d-t[i])+3n*t[i];
 for(let x=0;x<V;x++){let s=1n;for(let i=0;i<n;i++)s*=B(x,i)?3n*t[i]:4n*(d-t[i]); em+=s;}
 ck(ep===em);
}
// Exhaust balanced labeled partitions of 7 sites into three pairs plus one leftover.
const maskToI=m=>[0,1,2,3,4,5,6].filter(j=>B(m,j));
const slots=Array.from({length:128},(_,i)=>i).filter(i=>maskToI(i).length===2);
let num=0, freq=new Map();for(const i of slots)for(const j of slots)if(!(i&j))for(const k of slots)if(!((i|j)&k)){
  num++;for(const u of maskToI(i))for(const v of maskToI(j))for(const w of maskToI(k)){
    const key=(1<<u)|(1<<v)|(1<<w);freq.set(key,(freq.get(key)??0)+1);
  }
}
ck(freq.size===35);for(const z of freq.values())ck(z*35===num*8);
console.log(checks+" exact signed refresh, mixed L1, and partition checks");
