// Exact discrete regression for event-local square-root refresh.
const L=8,N=1<<L,D=18n, I=n=>Array.from({length:n},(_,k)=>k),cbit=(x,i)=>(x>>i)&1;
const pc=x=>x?1+pc(x&(x-1)):0;
const all=s=>I(N).filter(x=>(s&x)===x), pow=(x,j)=>x**BigInt(j);
let checks=0;const ck=b=>{if(!b)throw Error("weighted Hellinger");checks++;};
for(let seed=0;seed<8;seed++){
 const b=I(L).map(i=>(i+seed)%3===0?[2n,1n]:[1n,2n]);
 const p=(x,s)=>b.reduce((q,w,i)=>s&(1<<i)?q*w[cbit(x,i)]:q,1n);
 const a=I(N).map(x=>BigInt(11+((13*x+17*seed+pc(x)*x)%31)));
 const u=I(N).map(x=>BigInt((43*x+23*seed+7*pc(x)*x)%53));
 const w=u.map((v,x)=>v*a[x]);
 const K=I(4).map(c=>1+(c+seed)%2), S=I(4).map(c=>K[c]===1?[1<<(2*c),2<<(2*c)]:[3<<(2*c)]);
 const avg=(v,x,s)=>all(s).reduce((y,t)=>y+p(t,s)*v[(x&~s)|t],0n);
 const T=(v,c)=>I(N).map(x=>S[c].reduce((y,s)=>y+avg(v,x,s),0n)*D/(BigInt(S[c].length)*pow(3n,K[c])));
 const R=(v,c)=>T(v,c).map((y,x)=>D*v[x]-y);
 const Q=(v,i)=>I(N).map(x=>3n*v[x]-avg(v,x,1<<i));
 const norm=(v,mask)=>v.reduce((z,y,x)=>z+((mask===undefined||mask[x])?p(x,N-1)*y*y:0n),0n);
 const mul=(v)=>v.map((y,x)=>y*a[x]);
 const Z=norm(w);
 const eps=I(4).map(c=>{
  let n=1n,d=1n;
  for(const x of I(N))for(const i of [2*c,2*c+1]){const y=x^(1<<i);if(a[x]*d>a[y]*n){n=a[x];d=a[y];}}
  return [pow(n,K[c]),pow(d,K[c])];
 });
 const event=I(N).map(x=>I(4).every(c=>!!cbit(x,2*c)===!!cbit(x,2*c+1)));
 const iA=event.map(z=>z?1n:0n);
 for(let s=1;s<16;s++){
  const J=I(4).filter(c=>s&(1<<c)), k=J.length, JJ=I(4).filter(c=>!(s&(1<<c)));
  const n=J.reduce((v,c)=>v*eps[c][0],1n),d=J.reduce((v,c)=>v*eps[c][1],1n);
  const parts=I(1<<k).map(t=>J.map((c,j)=>2*c+cbit(t,j)));
  const en=parts.reduce((v,B)=>v+norm(mul(B.reduce(Q,u))),0n)*J.reduce((v,c)=>v*BigInt(K[c]),1n),ed=pow(18n,k);
  const ru=J.reduce(R,u), rw=J.reduce(R,w), hru=mul(ru);
  ck(norm(hru)*d*d*ed<=pow(D,2*k)*n*n*en);
  const dif=rw.map((z,x)=>z-hru[x]), c0=(pow(2n,k)-1n)*(n-d);
  ck(norm(dif)*d*d<=pow(D,2*k)*Z*c0*c0);
  const v=JJ.reduce(T,rw),x1=JJ.reduce(T,iA), mx=x1.reduce((a,b)=>a>b?a:b,0n);
  ck(norm(v,event)<=norm(rw)*mx*pow(D,4-k));
 }
}
console.log(`${checks} exact weighted ANOVA, refresh commutator and event Cauchy checks passed.`);
